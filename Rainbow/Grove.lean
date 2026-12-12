import Rainbow.Stem

/-!
# Forests with long subdivisions

The original vertices R may support further attachments. Each new path
meets the previous graph at its starting vertex and makes only its final
vertex available for future attachments. An embedding needs to preserve
the distinguished host set only at the original vertices.
-/

open Finset
namespace Rainbow
variable {W V C : Type*} [DecidableEq W]
  {R X : Finset W} {E : Finset (W × W)} {l h : ℕ}
  {a : ℕ → W} {S T : Finset V} {c : V → V → C}

inductive Grove : Finset W → Finset W → Finset (W × W) → Prop
  | empty : Grove ∅ ∅ ∅
  | isolated {R X E} (old : Grove R X E) {u : W} (fresh : u ∉ X) :
      Grove (insert u R) (insert u X) E
  | path {R X E} (old : Grove R X E) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (inj : Set.InjOn a ↑(range (l+1))) (root : a 0 ∈ R)
      (fresh : ∀ i, 0 < i → i ≤ l → a i ∉ X) :
      Grove (insert (a l) R) (X ∪ (range (l+1)).image a) (E ∪ stemEdges l a)

theorem Grove.roots (p : Grove R X E) : R ⊆ X := by
  induction p with
  | empty => exact Subset.rfl
  | isolated _ _ ih => exact insert_subset (mem_insert_self ..) (ih.trans (subset_insert ..))
  | path _ _ a _ _ _ ih =>
    exact insert_subset (mem_union_right _ (mem_image_of_mem a (mem_range.mpr (Nat.lt_succ_self _))))
      (ih.trans (subset_union_left ..))

private theorem forest_path (p : ForestOver ∅ ∅ X E)
    (inj : Set.InjOn a ↑(range (l+1))) (root : a 0 ∈ X)
    (fresh : ∀ i, 0 < i → i ≤ l → a i ∉ X) (j : ℕ) (hj : j ≤ l) :
    ForestOver ∅ ∅ (X ∪ (range (j+1)).image a) (E ∪ stemEdges j a) := by
  induction j with
  | zero =>
    have sub : (range (0+1)).image a ⊆ X := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have : i = 0 := by have := mem_range.mp hi; omega
      rwa [this]
    rw [union_eq_left.mpr sub]
    simpa [stemEdges] using p
  | succ j ih =>
    have prev := ih (by omega)
    have mem : a j ∈ X ∪ (range (j+1)).image a :=
      mem_union_right _ (mem_image_of_mem a (mem_range.mpr (by omega)))
    have out : a (j+1) ∉ X ∪ (range (j+1)).image a := by
      intro ht
      rcases mem_union.mp ht with old|new
      · exact fresh _ (by omega) hj old
      obtain ⟨i,hi,eq⟩ := mem_image.mp new
      have il := mem_range.mp hi
      have e : i = j+1 := inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
      omega
    have newEdges : stemEdges (j+1) a = insert (a j,a (j+1)) (stemEdges j a) := by
      unfold stemEdges
      rw [range_add_one,image_insert]
    rw [range_add_one,image_insert,union_insert,newEdges,union_insert]
    exact prev.leaf mem out

theorem Grove.forest (p : Grove R X E) : ForestOver ∅ ∅ X E := by
  induction p with
  | empty => exact .start
  | isolated _ fresh ih => exact ih.isolated fresh
  | path old _ _ inj root fresh ih =>
    exact forest_path ih inj (old.roots root) fresh _ le_rfl

theorem Grove.info (p : Grove R X E) :
    E.card ≤ X.card ∧ (∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) ∧ R ⊆ X :=
  ⟨(p.forest.info .empty).1,(p.forest.info .empty).2,p.roots⟩

theorem Grove.oriented (p : Grove R X E) : Graph.Oriented E :=
  Graph.oriented (X := X) ⟨∅,∅,.empty,p.forest⟩

/-- The source may itself be occupied. Only the positive indices must
avoid the occupied set, including the final vertex in T. -/
def StrongPaths (c : V → V → C) (S T : Finset V) (h : ℕ) : Prop :=
  ∀ v ∈ T, ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∀ l : ℕ, 3 ≤ l → l ≤ h → ∃ f, Trail c S F f l ∧ f 0 = v ∧ f l ∈ T ∧
      ∀ i, 0 < i → i ≤ l → f i ∉ U

omit [DecidableEq W] in
private theorem path_map (inj : Set.InjOn a ↑(range (l+1)))
    (fresh : ∀ i, 0 < i → i ≤ l → a i ∉ X) {v : ℕ → V} {f : W → V}
    (v0 : v 0 = f (a 0)) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ (∀ i ≤ l, g (a i) = v i) := by
  let u : ↥(range (l+1)) → W := fun i => a i.val
  let w : ↥(range (l+1)) → V := fun i => v i.val
  have iu : Function.Injective u := fun i j eq => Subtype.ext (inj i.property j.property eq)
  let g := Function.extend u w f
  have at_i (i : ℕ) (hi : i ≤ l) : g (a i) = v i :=
    iu.extend_apply w f ⟨i,mem_range.mpr (by omega)⟩
  refine ⟨g,?_,at_i⟩
  intro x hx
  by_cases centre : x = a 0
  · rw [centre,at_i 0 (Nat.zero_le l),v0]
  apply Function.extend_apply'
  rintro ⟨i,rfl⟩
  exact fresh i.val (Nat.pos_of_ne_zero (fun h => centre (congrArg a h)))
    (Nat.le_of_lt_succ (mem_range.mp i.property)) hx

private theorem insert_free {I J : Type*} [DecidableEq I] [DecidableEq J]
    {f g : I → J} {s : Finset I} {i : I}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x) (new : g i ∉ s.image f) :
    Set.InjOn g ↑(insert i s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl | ox <;> rcases mem_insert.mp hy with rfl | oy
  · rfl
  · exact (new (mem_image.mpr ⟨y,oy,(agree y oy).symm.trans eq.symm⟩)).elim
  · exact (new (mem_image.mpr ⟨x,ox,(agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox,agree y oy] at eq
    exact old ox oy eq

variable [DecidableEq V] [DecidableEq C]

omit [DecidableEq C] in
private theorem insert_vertex {u : W} {y : V} {f : W → V}
    (fresh : u ∉ X) (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X)
    (hy : y ∈ S) (free : y ∉ X.image f) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ g u = y ∧
      (∀ x ∈ insert u X, g x ∈ S) ∧ Set.InjOn g ↑(insert u X) := by
  let g := Function.update f u y
  have same : ∀ x ∈ X, g x = f x :=
    fun x hx => Function.update_of_ne (show x ≠ u from fun eq => fresh (eq ▸ hx)) _ _
  have read : g u = y := Function.update_self ..
  refine ⟨g,same,read,?_,insert_free vf same (read.symm ▸ free)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | old
  · rwa [read]
  · rw [same _ old]
    exact inside _ old

theorem grove_place (p : Grove R X E) (sub : T ⊆ S) (many : h < T.card)
    (supply : StrongPaths c S T h) (size : X.card ≤ h) :
    ∃ f : W → V, (∀ x ∈ R, f x ∈ T) ∧ (∀ x ∈ X, f x ∈ S) ∧
      Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E := by
  induction p with
  | empty =>
    obtain ⟨y,_⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨fun _ => y,by simp⟩
  | @isolated R X E old u fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,root,loc,vf,ef⟩ := ih (by omega)
    have few : (X.image f).card ≤ h := card_image_le.trans (by omega)
    obtain ⟨y,hy,free⟩ := not_subset.mp (show ¬ T ⊆ X.image f from
      fun inc => (not_le_of_gt many) ((card_le_card inc).trans few))
    obtain ⟨g,same,read,inside,vg⟩ := insert_vertex fresh loc vf (sub hy) free
    refine ⟨g,?_,inside,vg,ef.congr (fun e he => (tint_eq old.info.2.1 same e he).symm)⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | ho
    · rwa [read]
    rw [same x (old.roots ho)]
    exact root x ho
  | @path R X E old l hl a inj root fresh ih =>
    have few : X.card ≤ h := (card_le_card (subset_union_left ..)).trans size
    have len : l+1 ≤ h := by
      have z := (card_le_card (subset_union_right ..)).trans size
      rwa [card_image_iff.mpr inj,card_range] at z
    obtain ⟨f,starts,loc,vf,ef⟩ := ih few
    obtain ⟨v,path,v0,vl,avoid⟩ := supply _ (starts _ root) (X.image f) (E.image (tint c f))
      (card_image_le.trans few) (card_image_le.trans (old.info.1.trans few)) l hl (by omega)
    obtain ⟨g,same,read⟩ := path_map inj fresh v0
    refine ⟨g,?_,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|ho
      · rwa [read _ le_rfl]
      rw [same x (old.roots ho)]
      exact starts x ho
    · intro x hx
      rcases mem_union.mp hx with ho|hn
      · rw [same _ ho]
        exact loc x ho
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      have il := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [read _ il]
      exact path.sub _ il
    · refine glue_injection vf same path.inj (fun i hi => read i (Nat.le_of_lt_succ hi)) ?_
      intro x hx i hi eq
      by_cases z : i = 0
      · subst i
        exact vf hx (old.roots root) (eq.trans v0)
      exact (avoid i (Nat.pos_of_ne_zero z) (by omega) (mem_image.mpr ⟨x,hx,eq⟩)).elim
    · refine glue_injection ef (tint_eq old.info.2.1 same) path.diff ?_ ?_
      · intro i hi
        change c (g (a i)) (g (a (i+1))) = c (v i) (v (i+1))
        rw [read i hi.le,read (i+1) hi]
      · intro e he i hi eq
        exact (path.ok i hi (mem_image.mpr ⟨e,he,eq⟩)).elim

private theorem forest_layers (p : ForestOver ∅ ∅ X E) (deepest : (layer c h T h).Nonempty)
    (j : ℕ) (size : j + X.card ≤ h) : Placed c (layer c h T j) X E := by
  induction p generalizing j with
  | start =>
    obtain ⟨y,_⟩ := deepest
    exact ⟨fun _ => y,by simp⟩
  | @isolated X E old u fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef⟩ := ih (j+1) (by omega)
    obtain ⟨z,hz⟩ := deepest
    have here : z ∈ layer c h T (j+1) := layer_nested c h T (by omega : j+1 ≤ h) hz
    obtain ⟨y,hy,free,_⟩ := layer_next here (X.image f) ∅
      (card_image_le.trans (by omega)) (by simp)
    obtain ⟨g,same,_,inside,vg⟩ := insert_vertex fresh
      (fun x hx => layer_nested c h T (Nat.le_succ j) (loc x hx)) vf hy free
    exact ⟨g,inside,vg,ef.congr (fun e he => (tint_eq (old.info .empty).2 same e he).symm)⟩
  | @leaf X E old x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef⟩ := ih (j+1) (by omega)
    obtain ⟨y,hy,free,safe⟩ := layer_next (loc x parent) (X.image f) (E.image (tint c f))
      (card_image_le.trans (by omega)) (card_image_le.trans ((old.info .empty).1.trans (by omega)))
    obtain ⟨g,same,read,inside,vg⟩ := insert_vertex fresh
      (fun z hz => layer_nested c h T (Nat.le_succ j) (loc z hz)) vf hy free
    refine ⟨g,inside,vg,insert_free ef (tint_eq (old.info .empty).2 same) ?_⟩
    change c (g x) (g u) ∉ _
    rwa [same _ parent,read]

/-- When T is large, the entire forest can be embedded inside T. -/
theorem grove_all {B : Finset C} {b A : ℕ} (p : Grove R X E) (H : Caps c S B b A)
    (hh : 3 ≤ h) (sub : T ⊆ S) (many : (5*h*h+2)*b < T.card) (size : X.card ≤ h) :
    ∃ f : W → V, (∀ x ∈ R, f x ∈ T) ∧ (∀ x ∈ X, f x ∈ S) ∧
      Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E := by
  have deepSize : T.card ≤ (layer c h T h).card + h*(5*h*b) :=
    deep_loss (F := ∅) (H.sub sub Subset.rfl) hh (by simp) h
  have live : (layer c h T h).Nonempty := card_pos.mp (by linarith only [many,deepSize,H.pos])
  obtain ⟨f,loc,vf,ef⟩ := forest_layers p.forest live 0 (by omega)
  exact ⟨f,fun x hx => loc x (p.roots hx),fun x hx => sub (loc x hx),vf,ef⟩

end Rainbow
