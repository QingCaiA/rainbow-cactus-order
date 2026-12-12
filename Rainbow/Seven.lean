import Rainbow.ThreeChain
import Rainbow.Stem

/-!
# A second cactus on seven vertices

The three triangles now have a common centre. The same oriented edges
certify a construction with three cycle attachments and a bouquet on
a path of length zero.
-/

open Finset
namespace Rainbow.Graph

/-- The cliques on 012, 034 and 056. Nonzero vertices are paired
by the map taking 1,2 to 1, 3,4 to 2 and 5,6 to 3. -/
def Flower (x y : Fin 7) : Prop :=
  x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x.val+1)/2 = (y.val+1)/2)

noncomputable instance : DecidableRel Flower := fun x y => by unfold Flower; infer_instance

theorem flower_sym (x y : Fin 7) (e : Flower x y) : Flower y x := by
  refine ⟨e.1.symm,?_⟩
  rcases e.2 with a|b|c
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr c.symm)

theorem flower_loop (x : Fin 7) : ¬ Flower x x := fun e => e.1 rfl

private noncomputable def petal (y z : Fin 7) (i : ℕ) : Fin 7 :=
  if i = 1 then y else if i = 2 then z else 0

private theorem flower_add {n : ℕ} {X : Finset (Fin 7)} {E : Finset (Fin 7 × Fin 7)}
    (old : Cactus n X E ∧ EndBouquets 0 (fun _ => (0 : Fin 7)) X E)
    (y z : Fin 7) (hy : y ∉ X) (hz : z ∉ X) (ne : y ≠ z) :
    Cactus (n+1) (insert z (insert y X)) (insert (z,0) (insert (y,z) (insert (0,y) E))) ∧
    EndBouquets 0 (fun _ => (0 : Fin 7)) (insert z (insert y X))
      (insert (z,0) (insert (y,z) (insert (0,y) E))) := by
  have hx : (0 : Fin 7) ∈ X :=
    old.2.bouquets.mono.1 (mem_image_of_mem _ (mem_range.mpr (by decide : 0 < 0+1)))
  have xy : 0 ≠ y := fun e => hy (e ▸ hx)
  have xz : 0 ≠ z := fun e => hz (e ▸ hx)
  have inj : Set.InjOn (petal y z) ↑(range 3) := by
    intro i hi j hj eq
    have ii : i = 0 ∨ i = 1 ∨ i = 2 := by have := mem_range.mp hi; omega
    have jj : j = 0 ∨ j = 1 ∨ j = 2 := by have := mem_range.mp hj; omega
    rcases ii with rfl|rfl|rfl <;> rcases jj with rfl|rfl|rfl <;>
      first | rfl | exact (xy eq).elim | exact (xy eq.symm).elim
            | exact (xz eq).elim | exact (xz eq.symm).elim
            | exact (ne eq).elim | exact (ne eq.symm).elim
  have fresh : ∀ i < 3, i ≠ 0 → petal y z i ∉ X := by
    intro i hi hi0
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · exact hy
    · exact hz
  have r : range 3 = {0,1,2} := by decide
  have vertices : X ∪ (range 3).image (petal y z) = insert z (insert y X) := by
    ext u
    simp only [r,image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
    change u ∈ X ∨ u = 0 ∨ u = y ∨ u = z ↔ _
    by_cases h : u = 0
    · subst u; simp [hx]
    · simp only [h,false_or]
      tauto
  have edges : E ∪ ringEdges 3 (petal y z) =
      insert (z,0) (insert (y,z) (insert (0,y) E)) := by
    ext e
    simp only [ringEdges,r,image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
    change e ∈ E ∨ e = (0,y) ∨ e = (y,z) ∨ e = (z,0) ↔ _
    tauto
  rw [← vertices,← edges]
  exact ⟨old.1.cycle le_rfl _ rfl inj hx fresh, old.2.add le_rfl _ rfl inj (.inl rfl) fresh⟩

theorem flower_cert : ∃ E, Cactus 3 (univ : Finset (Fin 7)) E ∧ Covers Flower univ E ∧
    EndBouquets 0 (fun _ => (0 : Fin 7)) univ E ∧ Cyclic univ E := by
  have point : Cactus 0 {(0 : Fin 7)} ∅ ∧ EndBouquets 0 (fun _ => (0 : Fin 7)) {0} ∅ := by
    refine ⟨.point _,?_⟩
    simpa [stemEdges] using (EndBouquets.start (l := 0) (a := fun _ => (0 : Fin 7)))
  have a := flower_add point 1 2 (by decide) (by decide) (by decide)
  have b := flower_add a 3 4 (by decide) (by decide) (by decide)
  have d := flower_add b 5 6 (by decide) (by decide) (by decide)
  have all : ({6,5,4,3,2,1,0} : Finset (Fin 7)) = univ := by decide
  rw [all] at d
  refine ⟨_,d.1,?_,d.2,d.2.cyclic ?_⟩
  · unfold Covers
    decide
  · decide

end Rainbow.Graph
