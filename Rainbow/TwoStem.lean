import Rainbow.Stem

/-!
# A prescribed terminal cycle and a bouquet at the other end

The path and its terminal cycle may be found together. Supply at the
initial point then suffices for all remaining petals. The path length
can be zero, one, two or larger.
-/

open Finset
namespace Rainbow
variable {W V C : Type*} [DecidableEq W]
  {X : Finset W} {E : Finset (W × W)} {l m h : ℕ}
  {a b : ℕ → W} {f : ℕ → V} {c : V → V → C} {S : Finset V}

inductive OneEndBouquets (l : ℕ) (a : ℕ → W) : Finset W → Finset (W × W) → Prop
  | start {m : ℕ} (hm : 3 ≤ m) (b : ℕ → W)
      (cl : b m = b 0) (inj : Set.InjOn b ↑(range m))
      (root : b 0 = a l) (fresh : ∀ i < m, i ≠ 0 → b i ∉ (range (l+1)).image a) :
      OneEndBouquets l a ((range (l+1)).image a ∪ (range m).image b)
        (stemEdges l a ∪ ringEdges m b)
  | add {X E} (old : OneEndBouquets l a X E) {m : ℕ} (hm : 3 ≤ m) (b : ℕ → W)
      (cl : b m = b 0) (inj : Set.InjOn b ↑(range m))
      (root : b 0 = a 0) (fresh : ∀ i < m, i ≠ 0 → b i ∉ X) :
      OneEndBouquets l a (X ∪ (range m).image b) (E ∪ ringEdges m b)

theorem OneEndBouquets.toEnd (p : OneEndBouquets l a X E) : EndBouquets l a X E := by
  induction p with
  | start hm b cl inj root fresh => exact .add .start hm b cl inj (.inr root) fresh
  | add _ hm b cl inj root fresh ih => exact ih.add hm b cl inj (.inl root) fresh

theorem OneEndBouquets.cyclic (p : OneEndBouquets l a X E) : Cyclic X E := by
  cases p with
  | start hm b cl inj _ _ | add _ hm b cl inj _ _ =>
    exact ⟨_,hm,b,cl,inj,fun i hi =>
      ⟨mem_union_right _ (mem_image_of_mem b (mem_range.mpr hi)),
        mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))⟩⟩

private theorem read_inj {u : ℕ → W} {v : ℕ → V} {g : W → V}
    (read : ∀ i < l, g (u i) = v i) (vi : Set.InjOn v ↑(range l)) :
    Set.InjOn g ↑((range l).image u) := by
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [read i (mem_range.mp hi),read j (mem_range.mp hj)] at eq
  exact congrArg u (vi hi hj eq)

variable [DecidableEq V] [DecidableEq C]

/-- Place the terminal cycle together with the stem without moving any stem vertex. -/
theorem stem_terminal (ai : Set.InjOn a ↑(range (l+1))) (hm : 3 ≤ m)
    (cl : b m = b 0) (inj : Set.InjOn b ↑(range m)) (root : b 0 = a l)
    (fresh : ∀ i < m, i ≠ 0 → b i ∉ (range (l+1)).image a)
    (path : Trail c S ∅ f l)
    (cycle : RootCycle c (S \ (verts f l).erase (f l)) (links c f l) (f l) m) :
    ∃ g : W → V, (∀ i ≤ l, g (a i) = f i) ∧
      (∀ x ∈ (range (l+1)).image a ∪ (range m).image b, g x ∈ S) ∧
      Set.InjOn g ↑((range (l+1)).image a ∪ (range m).image b) ∧
      Set.InjOn (tint c g) ↑(stemEdges l a ∪ ringEdges m b) := by
  let u : ↥(range (l+1)) → W := fun i => a i.val
  let v : ↥(range (l+1)) → V := fun i => f i.val
  have iu : Function.Injective u := fun i j e => Subtype.ext (ai i.property j.property e)
  let k := Function.extend u v (fun _ => f 0)
  have read (i : ℕ) (hi : i ≤ l) : k (a i) = f i :=
    iu.extend_apply v (fun _ => f 0) ⟨i,mem_range.mpr (by omega)⟩
  obtain ⟨r,r0,rc,ri,re,rm⟩ := cycle
  have start : r 0 = k (b 0) := by rw [root,read _ le_rfl,r0]
  obtain ⟨g,agree,petal⟩ := glue_maps hm cl inj fresh rc start
  have stem (i : ℕ) (hi : i ≤ l) : g (a i) = f i :=
    (agree _ (mem_image_of_mem a (mem_range.mpr (by omega)))).trans (read i hi)
  have edge (i : ℕ) (hi : i < l) : tint c g (a i,a (i+1)) = c (f i) (f (i+1)) := by
    change c (g (a i)) (g (a (i+1))) = _
    rw [stem _ hi.le,stem _ hi]
  refine ⟨g,stem,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with old | new
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp old
      have il := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [stem i il]
      exact path.sub _ il
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp new
      rw [petal _ (mem_range.mp hi).le]
      exact (mem_sdiff.mp (rm i (mem_range.mp hi)).1).1
  · have old : Set.InjOn g ↑((range (l+1)).image a) :=
      read_inj (fun i hi => stem i (Nat.le_of_lt_succ hi)) path.inj
    refine glue_injection old (fun _ _ => rfl) ri (fun i hi => petal i hi.le) ?_
    intro x hx j hj eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have il := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [stem i il] at eq
    have same : f i = f l := by
      by_contra ne
      exact (mem_sdiff.mp (rm j hj).1).2 (eq ▸ mem_erase.mpr ⟨ne,mem_vert f il⟩)
    have ilast := path.inj hi (mem_range.mpr (Nat.lt_succ_self l)) same
    have jfirst : j = 0 := ri (mem_range.mpr hj) (mem_range.mpr (by omega))
      (eq.symm.trans (same.trans r0.symm))
    rw [ilast,jfirst,root]
  · have old : Set.InjOn (tint c g) ↑(stemEdges l a) :=
      read_inj (u := fun i => (a i,a (i+1))) edge path.diff
    refine glue_injection old (fun _ _ => rfl) re ?_ ?_
    · intro i hi
      change c (g (b i)) (g (b (i+1))) = _
      rw [petal i hi.le,petal _ hi]
    · intro e he j hj eq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      rw [edge _ (mem_range.mp hi)] at eq
      exact ((rm j hj).2 (eq ▸ mem_link c f (mem_range.mp hi))).elim

theorem one_stem_extend (ai : Set.InjOn a ↑(range (l+1))) (p : OneEndBouquets l a X E)
    (size : X.card*2 ≤ h) (hh : 3 ≤ h)
    (offer : ∀ m, 3 ≤ m → m ≤ h → ∃ f : ℕ → V, Trail c S ∅ f l ∧
      RootSupply c S (f 0) h ∧
      RootCycle c (S \ (verts f l).erase (f l)) (links c f l) (f l) m) :
    ∃ g : W → V, RootSupply c S (g (a 0)) h ∧ (∀ x ∈ X, g x ∈ S) ∧
      Set.InjOn g ↑X ∧ Set.InjOn (tint c g) ↑E := by
  induction p with
  | @start m hm b cl inj root fresh =>
    have ml : m ≤ h := by
      have le := card_le_card (subset_union_right (s₁ := (range (l+1)).image a)
        (s₂ := (range m).image b))
      rw [card_image_iff.mpr inj,card_range] at le
      omega
    have ready := offer (min m h) (le_min hm hh) (min_le_right ..)
    rw [min_eq_left ml] at ready
    obtain ⟨f,path,supply,cycle⟩ := ready
    obtain ⟨g,read,inside,vg,eg⟩ := stem_terminal ai hm cl inj root fresh path cycle
    exact ⟨g,by rwa [read 0 (Nat.zero_le l)],inside,vg,eg⟩
  | @add X E old m hm b cl inj root fresh ih =>
    have base := old.toEnd.bouquets.mono.1
    have center : a 0 ∈ X := base (mem_image_of_mem a (mem_range.mpr (by omega)))
    have br : b 0 ∈ X := root.symm ▸ center
    have eq := petal_card hm inj br fresh
    have nx : 0 < X.card := card_pos.mpr ⟨_,center⟩
    obtain ⟨g,supply,inside,vg,eg⟩ := ih (by omega)
    obtain ⟨ne,ends⟩ := old.toEnd.info ai
    have good : RootSupply c S (g (b 0)) h := by rwa [root]
    obtain ⟨k,same,loc,vk,ek⟩ := extend_petal hm cl inj br fresh ends
      (by omega) (by omega) (by omega) inside vg eg good
    exact ⟨k,by rwa [same _ center],loc,vk,ek⟩

theorem one_stem_place (ai : Set.InjOn a ↑(range (l+1))) (p : OneEndBouquets l a X E)
    (size : X.card*2 ≤ h) (hh : 3 ≤ h)
    (offer : ∀ m, 3 ≤ m → m ≤ h → ∃ f : ℕ → V, Trail c S ∅ f l ∧
      RootSupply c S (f 0) h ∧
      RootCycle c (S \ (verts f l).erase (f l)) (links c f l) (f l) m) :
    Placed c S X E := by
  obtain ⟨g,_,inside,vg,eg⟩ := one_stem_extend ai p size hh offer
  exact ⟨g,inside,vg,eg⟩

end Rainbow
