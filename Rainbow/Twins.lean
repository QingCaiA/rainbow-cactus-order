import Rainbow.Connect
import Rainbow.Rotate

/-!
# A bridge of length two

If the two nominated vertices have identical colours to all other vertices,
a rainbow path of length two between them is impossible. Instead, build
the second cycle through one of them with a useful first neighbour and
move the attachment to that neighbour. The two-step return property can
be used again after the cycle is fixed, this time towards the other twin.
-/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A h l : ℕ} {v w : V}

noncomputable def twinRate (h : ℕ) : ℕ := bridgeRate h + 1

private def UsefulRing (c : V → V → C) (S : Finset V) (B : Finset C) (w : V) (h l : ℕ) :
    Prop :=
  ∃ g : ℕ → V, g l = g 0 ∧ Set.InjOn g ↑(range l) ∧
    Set.InjOn (fun i => c (g i) (g (i+1))) ↑(range l) ∧
    (∀ i < l, g i ∈ S) ∧ FinishAt c (nbr c S B w) w h (g 1)

private lemma twin_walk (H : Caps c S B b A)
    (sub : T ⊆ nbr c S B w) (good : ∀ y ∈ T, FinishAt c (nbr c S B w) w h y)
    {f : ℕ → V} {m j : ℕ} (p : Trail c S ∅ f m) (src : f 0 = w)
    (first : f 1 ∈ T) (hm : 1 ≤ m) (pos : f m ∈ deep c T ∅ h j) (size : m+j+2 ≤ h) :
    UsefulRing c S B w h (m+j+2) := by
  induction j generalizing f m with
  | zero =>
    obtain ⟨x,hx,out,ex,ew,ne⟩ := good _ pos (verts f m) (links c f m)
      ((verts_le f m).trans (by omega)) ((links_le c f m).trans (by omega))
    have path := p.step (mem_nbr.mp hx).1 out (by simp) ex
    have fresh : c (snoc f m x (m+1)) w ∉ links c (snoc f m x) (m+1) := by
      rw [snoc_last,H.sym x w,links_snoc]
      simp [ew,ne.symm]
    refine ⟨snoc (snoc f m x) (m+1) w, ?_, ?_, path.diff_snoc fresh, ?_, ?_⟩
    · rw [snoc_last,snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _),src]
    · intro i hi k hk eq
      have il := mem_range.mp hi
      have kl := mem_range.mp hk
      rw [snoc_old _ _ (by omega : i ≤ m+1),snoc_old _ _ (by omega : k ≤ m+1)] at eq
      exact path.inj hi hk eq
    · intro i hi
      rw [snoc_old _ _ (by omega : i ≤ m+1)]
      exact path.sub _ (by omega)
    · rw [snoc_old _ _ (by omega : 1 ≤ m+1),snoc_old _ _ hm]
      exact good _ first
  | succ j ih =>
    change f m ∈ core c (deep c T ∅ h j) ∅ (2*h) at pos
    obtain ⟨x,hx,out,ok,unused,_⟩ := step_out (f := f) (m := m) pos (by omega) (c w w)
    have xs := (mem_nbr.mp (sub (deep_sub _ _ _ _ _ hx))).1
    rw [show m+(j+1)+2 = m+1+j+2 by omega]
    apply ih (p.step xs out ok unused)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rwa [snoc_old _ _ hm]
    · omega
    · rwa [snoc_last]
    · omega

private lemma twin_ring (H : Caps c S B b A) (hh : 3 ≤ h) (hw : w ∈ S)
    (dw : bridgeRate h*b < (nbr c S B w).card) (hl : 3 ≤ l) (lh : l ≤ h) :
    UsefulRing c S B w h l := by
  obtain ⟨T,sub,good,big⟩ := bridge_room H hh hw dw (l-3) (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (deep c T ∅ h (l-3)).card by omega)
  have yt := deep_sub _ _ _ _ _ hy
  obtain ⟨ys,wy,_⟩ := mem_nbr.mp (sub yt)
  have p := (Trail.start c ∅ hw).step ys (by simp [verts,wy.symm]) (by simp) (by simp [links])
  have ring := twin_walk H sub good (j := l-3) p rfl yt le_rfl hy (by omega)
  rwa [show 1+(l-3)+2 = l by omega] at ring

private lemma join_twins (H : Caps c S B b A)
    (hv : v ∈ S) (hl : 3 ≤ l) (lh : l ≤ h)
    (twins : ∀ x ∈ S, v ≠ x → w ≠ x → c v x = c w x)
    (ring : UsefulRing c (S.erase v) B w h l) :
    ∃ f : ℕ → V, Trail c S ∅ f 2 ∧ f 0 = v ∧
      RootCycle c (S \ (verts f 2).erase (f 2)) (links c f 2) (f 2) l := by
  obtain ⟨g,cl,iv,ic,sub,good⟩ := ring
  obtain ⟨x,hx,out,gy,wx,diff⟩ := good ((range l).image g) (links c g l)
    (card_image_le.trans ((card_range _).le.trans lh)) ((links_le c g l).trans lh)
  obtain ⟨xs,neq,_⟩ := mem_nbr.mp hx
  obtain ⟨xv,xS⟩ := mem_erase.mp xs
  obtain ⟨yv,yS⟩ := mem_erase.mp (sub 1 (by omega))
  have xy : x ≠ g 1 := fun eq => out (mem_image.mpr ⟨1,mem_range.mpr (by omega),eq.symm⟩)
  have twin := twins x xS xv.symm neq
  have diff' : c x (g 1) ≠ c v x := by rwa [H.sym x (g 1),twin]
  obtain ⟨f,p,src,dst,col,vs⟩ := seed hv xS xv.symm (F := ∅) (by simp)
    yS yv.symm xy (by simp) diff'
  refine ⟨f,p,src,?_⟩
  rw [vs,col,dst,H.sym x (g 1),twin]
  apply rotate_root (show 1 < l by omega) cl iv ic
  intro i hi
  obtain ⟨iv0,is⟩ := mem_erase.mp (sub i hi)
  have ix : g i ≠ x := fun e => out (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
  refine ⟨mem_sdiff.mpr ⟨is,?_⟩,?_⟩
  · simp [iv0,ix]
  · intro e
    rcases mem_insert.mp e with same | other
    · exact gy (same ▸ mem_link c g hi)
    · exact wx ((mem_singleton.mp other) ▸ mem_link c g hi)

private lemma twin_degree (H : Caps c S B b A)
    (twins : ∀ x ∈ S, v ≠ x → w ≠ x → c v x = c w x)
    (many : 2*(twinRate h*b) < (nbr c S B v).card + (nbr c S B w).card) :
    bridgeRate h*b < (nbr c (S.erase v) B w).card := by
  let N := nbr c (S.erase v) B w
  have left : nbr c S B v ⊆ insert w N := by
    intro x hx
    obtain ⟨xs,vx,col⟩ := mem_nbr.mp hx
    by_cases eq : w = x
    · exact mem_insert.mpr (Or.inl eq.symm)
    rw [twins _ xs vx eq] at col
    exact mem_insert_of_mem (mem_nbr.mpr ⟨mem_erase.mpr ⟨vx.symm,xs⟩,eq,col⟩)
  have right : nbr c S B w ⊆ insert v N := by
    intro x hx
    obtain ⟨xs,wx,col⟩ := mem_nbr.mp hx
    by_cases eq : x = v
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert_of_mem (mem_nbr.mpr ⟨mem_erase.mpr ⟨eq,xs⟩,wx,col⟩)
  have lv := (card_le_card left).trans (card_insert_le _ _)
  have rw0 := (card_le_card right).trans (card_insert_le _ _)
  change bridgeRate h*b < N.card
  rw [twinRate,add_mul,one_mul] at many
  have := H.pos
  omega

/-- A length-two bridge to a cycle. It suffices to control the sum of
the two small-colour degrees. The actual attachment may differ from w. -/
theorem two_bridge_cycle_sum (H : Caps c S B b A) (hh : 3 ≤ h)
    (hv : v ∈ S) (hw : w ∈ S) (ne : v ≠ w)
    (many : 2*(twinRate h*b) < (nbr c S B v).card + (nbr c S B w).card)
    (sup : RootSupply c S w h) (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h) :
    ∃ f : ℕ → V, Trail c S ∅ f 2 ∧ f 0 = v ∧
      RootCycle c (S \ (verts f 2).erase (f 2)) (links c f 2) (f 2) l := by
  by_cases twins : ∀ x ∈ S, v ≠ x → w ≠ x → c v x = c w x
  · have dw := twin_degree H twins many
    exact join_twins H hv hl lh twins (twin_ring (H.sub (erase_subset v S) Subset.rfl)
      hh (mem_erase.mpr ⟨ne.symm,hw⟩) dw hl lh)
  push_neg at twins
  obtain ⟨x,xs,vx,wx,diff⟩ := twins
  have diff' : c x w ≠ c v x := by rw [H.sym x w]; exact diff.symm
  obtain ⟨f,p,src,dst,_,_⟩ := seed hv xs vx (F := ∅) (by simp) hw ne wx.symm (by simp) diff'
  refine ⟨f,p,src,?_⟩
  rw [dst]
  exact sup _ _ ((card_le_card (erase_subset ..)).trans ((verts_le f 2).trans hh))
    ((links_le c f 2).trans (by omega)) (not_mem_erase w _) l hl lh

theorem two_bridge_cycle (H : Caps c S B b A) (hh : 3 ≤ h)
    (hv : v ∈ S) (hw : w ∈ S) (ne : v ≠ w)
    (dv : twinRate h*b < (nbr c S B v).card)
    (dw : twinRate h*b < (nbr c S B w).card)
    (sup : RootSupply c S w h) (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h) :
    ∃ f : ℕ → V, Trail c S ∅ f 2 ∧ f 0 = v ∧
      RootCycle c (S \ (verts f 2).erase (f 2)) (links c f 2) (f 2) l :=
  two_bridge_cycle_sum H hh hv hw ne (by omega) sup l hl lh

end Rainbow
