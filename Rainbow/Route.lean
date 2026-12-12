import Rainbow.Host
import Rainbow.TwoStem

/-! The two alternatives of the root lemma both supply stems. The
two-edge case is used only with a single prescribed terminal ring. -/
open Finset
namespace Rainbow
variable {W V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {B : Finset C} {c : V → V → C} {b A h l : ℕ}

private lemma rich_path (H : Caps c S B b A) (hh : 3 ≤ h) (sub : T ⊆ S)
    (many : (5*h*h+2)*b < T.card) (lh : l ≤ h) :
    ∃ f, Trail c S ∅ f l ∧ ∀ i ≤ l, f i ∈ T := by
  have loss := deep_loss (H.sub sub Subset.rfl) hh (F := ∅) (by simp) h
  have ne : (layer c h T h).Nonempty := card_pos.mp (by
    change 0 < (deep c T ∅ h h).card
    linarith only [many,loss,H.pos])
  have go (n : ℕ) (hn : n ≤ h) :
      ∃ f, Trail c S ∅ f n ∧ ∀ i ≤ n, f i ∈ layer c h T (h-n) := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := ne
      exact ⟨_,Trail.start c ∅ (sub (layer_sub c h T h hx)),fun _ _ => hx⟩
    | succ n ih =>
      obtain ⟨f,p,loc⟩ := ih (by omega)
      have here := loc n le_rfl
      rw [show h-n = h-(n+1)+1 by omega] at here
      obtain ⟨x,hx,out,fresh⟩ := layer_next here (verts f n) (links c f n)
        ((verts_le ..).trans hn) ((links_le ..).trans (by omega))
      refine ⟨_,p.step (sub (layer_sub _ _ _ _ hx)) out (by simp) fresh,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with a|rfl
      · rw [snoc_old _ _ (Nat.le_of_lt_succ a)]
        exact layer_nested _ _ _ (by omega : h-(n+1) ≤ h-n) (loc i (by omega))
      rwa [snoc_last]
  obtain ⟨f,p,m⟩ := go l lh
  exact ⟨f,p,fun i hi => layer_sub _ _ _ _ (m i hi)⟩

lemma ReadyHost.path (R : ReadyHost c S B b h) (H : Caps c S B b A)
    (hh : 3 ≤ h) (lh : l ≤ h) (skip : l ≠ 2) :
    ∃ f, Trail c S ∅ f l ∧ RootSupply c S (f 0) (h+1) ∧ RootSupply c S (f l) (h+1) := by
  rcases R with many|⟨T,t,many,rich⟩
  · obtain ⟨f,p,m⟩ := rich_path H hh (fun _ a => (mem_abundant.mp a).1) many lh
    exact ⟨f,p,(mem_abundant.mp (m 0 (by omega))).2,(mem_abundant.mp (m l le_rfl)).2⟩
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨vs,sv⟩ := mem_abundant.mp (t hv)
  obtain ⟨ws,sw⟩ := mem_abundant.mp (t hw)
  rcases Nat.eq_zero_or_pos l with rfl|pos
  · exact ⟨_,Trail.start c ∅ vs,sv,sv⟩
  by_cases short : l = 1
  · subst l
    have p := (Trail.start c ∅ vs).step ws (by simp [verts,ne.symm]) (by simp) (by simp [links])
    exact ⟨_,p,sv,sw⟩
  have enough : freeRate (h+1)*b ≤ linkRate (h+1)*b :=
    Nat.mul_le_mul_right _ (by unfold linkRate;omega)
  obtain ⟨f,p,a,e⟩ := free_bridge H (by omega) vs ws ne (enough.trans_lt (rich v hv))
    (enough.trans_lt (rich w hw)) l (by omega) (by omega) ∅ (by simp)
  exact ⟨f,p,by rwa [a],by rwa [e]⟩

lemma ReadyHost.short (R : ReadyHost c S B b h) (H : Caps c S B b A)
    (hh : 3 ≤ h) (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h+1) :
    ∃ f, Trail c S ∅ f 2 ∧ RootSupply c S (f 0) (h+1) ∧
      RootCycle c (S \ (verts f 2).erase (f 2)) (links c f 2) (f 2) l := by
  rcases R with many|⟨T,t,many,rich⟩
  · obtain ⟨f,p,m⟩ := rich_path H hh (fun _ a => (mem_abundant.mp a).1) many
      (by omega : 2 ≤ h)
    refine ⟨f,p,(mem_abundant.mp (m 0 (by omega))).2,?_⟩
    exact (mem_abundant.mp (m 2 le_rfl)).2 ((verts f 2).erase (f 2)) (links c f 2)
      ((card_le_card (erase_subset ..)).trans ((verts_le ..).trans (by omega)))
      ((links_le ..).trans (by omega)) (not_mem_erase (f 2) (verts f 2)) l hl lh
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨vs,sv⟩ := mem_abundant.mp (t hv)
  obtain ⟨ws,sw⟩ := mem_abundant.mp (t hw)
  have enough : twinRate (h+1)*b ≤ linkRate (h+1)*b :=
    Nat.mul_le_mul_right _ (by unfold linkRate;omega)
  obtain ⟨f,p,a,e⟩ := two_bridge_cycle H (by omega) vs ws ne
    (enough.trans_lt (rich v hv)) (enough.trans_lt (rich w hw)) sw l hl lh
  exact ⟨f,p,by rwa [a],e⟩

variable [DecidableEq W] {a : ℕ → W} {X : Finset W} {E : Finset (W × W)}

lemma ReadyHost.ends (R : ReadyHost c S B b h) (H : Caps c S B b A)
    (hh : 3 ≤ h) (size : X.card*2 ≤ h) (ai : Set.InjOn a ↑(range (l+1)))
    (p : EndBouquets l a X E) (skip : l ≠ 2) : Placed c S X E := by
  have len := card_le_card p.bouquets.mono.1
  rw [card_image_iff.mpr ai,card_range] at len
  obtain ⟨f,t,u,v⟩ := R.path H hh (by omega : l ≤ h) skip
  apply stem_place (h := h+1) ai p (by omega) t
  rintro j _ (rfl|rfl) <;> assumption

lemma ReadyHost.single (R : ReadyHost c S B b h) (H : Caps c S B b A)
    (hh : 3 ≤ h) (size : X.card*2 ≤ h) (ai : Set.InjOn a ↑(range (l+1)))
    (p : OneEndBouquets l a X E) : Placed c S X E := by
  by_cases e : l = 2
  · subst l
    exact one_stem_place ai p (size.trans (Nat.le_succ _)) (by omega) (R.short H hh)
  exact R.ends H hh size ai p.toEnd e

end Rainbow
