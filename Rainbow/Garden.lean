import Rainbow.Host

/-!
# Cycle bouquets at the original vertices of a subdivided forest

First embed the entire forest. Only its original vertices need images
supporting rooted cycles. The new cycles preserve every vertex already
placed, including all subdivision vertices.
-/

open Finset
namespace Rainbow
variable {V C W : Type*} [DecidableEq W]
  {R K X : Finset W} {D E : Finset (W × W)}
  {S T : Finset V} {B : Finset C} {c : V → V → C} {b A h : ℕ}

inductive Garden (R K : Finset W) (D : Finset (W × W)) :
    Finset W → Finset (W × W) → Prop
  | start : Garden R K D K D
  | add {X E} (old : Garden R K D X E) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
      (root : a 0 ∈ R) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) :
      Garden R K D (X ∪ (range l).image a) (E ∪ ringEdges l a)

theorem Garden.bouquets (p : Garden R K D X E) (g : Grove R K D) :
    Bouquets K D X E := by
  induction p with
  | start => exact .start
  | add _ hl a cl inj root fresh ih => exact ih.add hl a cl inj (g.roots root) fresh

variable [DecidableEq V] [DecidableEq C]

/-- Even if the source is among the occupied vertices, a sufficiently
large collection of high-degree vertices supplies a path to a fresh one. -/
theorem strong_paths (H : Caps c S B b A) (hh : 3 ≤ h) (sub : T ⊆ S)
    (many : h+1 < T.card) (high : ∀ v ∈ T, linkRate (h+1)*b < (nbr c S B v).card) :
    StrongPaths c S T h := by
  intro v hv U F hu hf l hl lh
  have few : (insert v U).card ≤ h+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right hu 1)
  obtain ⟨w,hw,out⟩ := not_subset.mp (show ¬ T ⊆ insert v U from
    fun t => (not_le_of_gt many) ((card_le_card t).trans few))
  have ne : v ≠ w := fun e => out (mem_insert.mpr (.inl e.symm))
  let L := S \ U.erase v
  have vl : v ∈ L := mem_sdiff.mpr ⟨sub hv,by simp⟩
  have wl : w ∈ L := mem_sdiff.mpr
    ⟨sub hw,fun e => out (mem_insert_of_mem (mem_erase.mp e).2)⟩
  have degree (x) (hx : x ∈ T) : freeRate (h+1)*b < (nbr c L B x).card := by
    have cover : nbr c S B x ⊆ nbr c L B x ∪ U := by
      intro y hy
      by_cases yu : y ∈ U
      · exact mem_union_right _ yu
      obtain ⟨ys,xy,col⟩ := mem_nbr.mp hy
      exact mem_union_left _ (mem_nbr.mpr
        ⟨mem_sdiff.mpr ⟨ys,fun e => yu (mem_erase.mp e).2⟩,xy,col⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have large := high x hx
    rw [linkRate,add_mul,add_mul] at large
    have room : h+1 ≤ (h+1)*b := Nat.le_mul_of_pos_right _ H.pos
    omega
  have cap : Caps c L B b A := H.sub sdiff_subset Subset.rfl
  obtain ⟨f,p,src,dst⟩ := free_bridge cap (by omega : 3 ≤ h+1) vl wl ne
    (degree v hv) (degree w hw) l hl (by omega) F (by omega)
  refine ⟨f,⟨p.inj,p.diff,fun i hi => (mem_sdiff.mp (p.sub i hi)).1,p.ok⟩,
    src,by rwa [dst],?_⟩
  intro i pos il iu
  have iv : f i ≠ v := by
    intro eq
    have : i = 0 := p.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
      (eq.trans src.symm)
    omega
  exact (mem_sdiff.mp (p.sub i il)).2 (mem_erase.mpr ⟨iv,iu⟩)

/-- The prescribed copy of the forest needs rooted supply only on R. -/
theorem Garden.extend (p : Garden R K D X E) (g : Grove R K D)
    {f : W → V} (inside : ∀ x ∈ K, f x ∈ S) (vf : Set.InjOn f ↑K)
    (ef : Set.InjOn (tint c f) ↑D) (supply : ∀ x ∈ R, RootSupply c S (f x) h)
    (size : X.card*2 ≤ h) :
    ∃ k : W → V, (∀ x ∈ K, k x = f x) ∧ (∀ x ∈ X, k x ∈ S) ∧
      Set.InjOn k ↑X ∧ Set.InjOn (tint c k) ↑E := by
  induction p with
  | start => exact ⟨f,fun _ _ => rfl,inside,vf,ef⟩
  | @add X E old l hl a cl inj root fresh ih =>
    have base := old.bouquets g
    have center := base.mono.1 (g.roots root)
    have eq := petal_card hl inj center fresh
    have nx : 0 < X.card := card_pos.mpr ⟨_,center⟩
    obtain ⟨u,agree,loc,vu,eu⟩ := ih (by omega)
    obtain ⟨few,ends⟩ := base.info (by have := g.info.1; omega) g.info.2.1
    have good : RootSupply c S (u (a 0)) h := by
      rw [agree _ (g.roots root)]
      exact supply _ root
    obtain ⟨k,same,new,vk,ek⟩ := extend_petal hl cl inj center fresh ends
      (by omega) (by omega) (by omega) loc vu eu good
    exact ⟨k,fun x hx => (same x (base.mono.1 hx)).trans (agree x hx),new,vk,ek⟩

theorem garden_place (H : Caps c S B b A) (hh : 3 ≤ h) (r : ReadyHost c S B b h)
    (g : Grove R K D) (p : Garden R K D X E) (size : X.card*2 ≤ h) :
    Placed c S X E := by
  have sub : abundant c S (h+1) ⊆ S := fun _ hv => (mem_abundant.mp hv).1
  have small : K.card ≤ h := (card_le_card (p.bouquets g).mono.1).trans (by omega)
  have base : ∃ f : W → V, (∀ x ∈ R, f x ∈ abundant c S (h+1)) ∧
      (∀ x ∈ K, f x ∈ S) ∧ Set.InjOn f ↑K ∧ Set.InjOn (tint c f) ↑D := by
    rcases r with big|⟨T,ts,many,high⟩
    · exact grove_all g H hh sub big small
    obtain ⟨f,root,loc,vf,ef⟩ := grove_place g (ts.trans sub) (by omega : h < T.card)
      (strong_paths H hh (ts.trans sub) many high) small
    exact ⟨f,fun x hx => ts (root x hx),loc,vf,ef⟩
  obtain ⟨f,root,loc,vf,ef⟩ := base
  obtain ⟨k,_,inside,vk,ek⟩ := p.extend g loc vf ef
    (fun x hx => (mem_abundant.mp (root x hx)).2) (by omega)
  exact ⟨k,inside,vk,ek⟩

end Rainbow
