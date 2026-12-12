import Rainbow.Garden
import Rainbow.Route
import Rainbow.Fringe
import Rainbow.Simultaneous

/-! Explicit positive families. All tests are on the target graph alone. -/
open Finset Filter
namespace Rainbow
open Layer
variable {W V C : Type*} [DecidableEq W] {X R : Finset W} {E D : Finset (W × W)}

/-- A path with end bouquets, a path with a single terminal petal, or a
subdivided forest with flowers at original vertices. -/
inductive Frame : Finset W → Finset (W × W) → Prop
  | ends {l : ℕ} {a : ℕ → W} {X E} (ai : Set.InjOn a ↑(range (l+1)))
      (p : EndBouquets l a X E) (skip : l ≠ 2) : Frame X E
  | single {l : ℕ} {a : ℕ → W} {X E} (ai : Set.InjOn a ↑(range (l+1)))
      (p : OneEndBouquets l a X E) : Frame X E
  | forest {R K D X E} (g : Grove R K D) (p : Garden R K D X E) : Frame X E

def Pattern (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ R D, Frame R D ∧ ForestOver R D X E

theorem Frame.pattern (p : Frame X E) : Pattern X E := ⟨X,E,p,.start⟩

theorem Frame.info (p : Frame X E) : E.card ≤ 2*X.card ∧
    (∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) ∧ Graph.Oriented E := by
  cases p with
  | ends ai q _ => exact ⟨(q.info ai).1,(q.info ai).2,q.oriented ai⟩
  | single ai q => exact ⟨(q.toEnd.info ai).1,(q.toEnd.info ai).2,q.toEnd.oriented ai⟩
  | @forest R K D X E g q =>
    have le : D.card ≤ 2*K.card := g.info.1.trans (by omega)
    have p := q.bouquets g
    have m := p.info le g.info.2.1
    exact ⟨m.1,m.2,p.oriented le g.info.2.1 g.oriented⟩

theorem Pattern.info (p : Pattern X E) : E.card ≤ 2*X.card ∧
    (∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) ∧ Graph.Oriented E := by
  obtain ⟨_,_,q,t⟩ := p
  obtain ⟨le,ends,ori⟩ := q.info
  exact ⟨(t.bounds le ends).1,(t.bounds le ends).2,t.orient le ends ori⟩

variable [DecidableEq V] [DecidableEq C] {S : Finset V} {c : V → V → C}
    {h b A : ℕ} {B : Finset C}

theorem Frame.place (p : Frame X E) (H : Caps c S B b A) (hh : 3 ≤ h)
    (r : ReadyHost c S B b h) (size : X.card*2 ≤ h) : Placed c S X E := by
  cases p with
  | ends ai q skip => exact r.ends H hh size ai q skip
  | single ai q => exact r.single H hh size ai q
  | forest g q => exact garden_place H hh r g q size

noncomputable def fixedCost (h : ℕ) :=
  roomRate (h+1) (linkRate (h+1)) + h*(40*h^2)

noncomputable def logCost (h : ℕ) := logarithmic (rootRate (h+1))

theorem pattern_force (p : Pattern X E) (H : Caps c S B b A)
    (hh : 3 ≤ h) (size : X.card*2 ≤ h) (ha : b ≤ A) (ns : S.card^2 ≤ b^3)
    (large : (fixedCost h : ℝ)*b^2 + (logCost h : ℝ)*A*(1+Real.log S.card)
      < mass c S B) : Copy c X E := by
  let T := layer c h S h
  have sub : T ⊆ S := layer_sub ..
  have drop : (mass c S B : ℝ) ≤ mass c T B + h*(40*(h:ℝ)^2*b^2) := by
    exact_mod_cast layer_mass (peel H hh) h
  have logs := mul_le_mul_of_nonneg_left (logCard_mono sub)
    (by positivity : (0:ℝ) ≤ (logCost h : ℝ)*A)
  have big : Excess c T B (h+1) (linkRate (h+1)) b A := by
    unfold fixedCost at large
    push_cast at large
    unfold Excess
    unfold logCost at logs large
    linarith only [drop,logs,large]
  have ht := H.sub sub (show B ⊆ B from Subset.rfl)
  have host := ready_host ht hh ha ((Nat.pow_le_pow_left (card_le_card sub) _).trans ns) big
  obtain ⟨_,_,base,t⟩ := p
  obtain ⟨le,ends,_⟩ := base.info
  exact fringe_place t le ends (base.place ht hh host
    ((Nat.mul_le_mul_right _ (card_le_card t.mono.1)).trans size)) host hh H.pos size

/-- One vector, before the colouring or the bounded target is chosen. -/
theorem pattern_forcing (h : ℕ) (hh : 3 ≤ h) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (J : Type*) [DecidableEq J] (Y : Finset J) (P : Finset (J × J)),
        Y.card*2 ≤ h → Pattern Y P → Copy c Y P := by
  obtain ⟨L,hl,ev⟩ := eventual_strong (fixedCost h) (logCost h)
  refine ⟨L,hl,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k hb hk
  obtain ⟨_,b,A,w,B,ws,bp,sq,ba,ns,wa,wb,large⟩ := hb
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sym,hw⟩ J _ Y P size p
  have H : Caps c univ B b A :=
    ⟨sym,bp,sq,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hw i
  apply pattern_force p H hh size ba (by simpa using ns)
  rw [card_univ,Fintype.card_fin,hm]
  push_cast
  linarith only [large,show 0 ≤ ∑ i ∈ B, (w i:ℝ) from sum_nonneg fun _ _ => Nat.cast_nonneg _]

end Rainbow
