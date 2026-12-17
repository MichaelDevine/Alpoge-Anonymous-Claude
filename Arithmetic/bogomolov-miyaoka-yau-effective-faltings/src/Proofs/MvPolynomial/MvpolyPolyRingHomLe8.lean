module
public import Proofs.Polynomial.PolyCoeffSumDefs
public import Proofs.Polynomial.PolyRingHomAlgHom11

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {ι : Type} {σ : AuxNs38} {R S : Type} [CommRing R] [CommRing S]

namespace AuxNs38

theorem aux_le_lem_2594 (σ : AuxNs38) : 8 ≤ σ.auxDef_1669 := by
  have := σ.two_le
  unfold auxDef_1669
  omega

theorem poly_lem_7 (x : σ.AuxInd2 → R) (c : σ.Γ) : (aux_sym_4716 x c).Monic :=
  poly_lem_154 _

theorem poly_eq_lem_143 [Nontrivial R] (x : σ.AuxInd2 → R) (c : σ.Γ) :
    (aux_sym_4716 x c).natDegree = σ.auxDef_1669 :=
  poly_eq_lem_91 _

theorem aux_lem_20963 (x : σ.AuxInd2 → R) (c : σ.Γ) : AuxNs5989 σ.auxDef_1669 (aux_sym_4716 x c) :=
  aux_lem_7175 _

theorem aux_lem_11053 (x : σ.AuxInd2 → R) (c : σ.Γ) (s : σ.aux_sym_4509) :
    AuxNs5989 (σ.wt s * σ.auxDef_1669 ^ 2) (aux_sym_1845 x c s) :=
  aux_lem_3817 _

theorem eq_of_ring_hom_lem_14 (f : R →+* S) (x : σ.AuxInd2 → R) (c : σ.Γ) :
    aux_sym_4716 (fun l => f (x l)) c = (aux_sym_4716 x c).map (mapRingHom f) :=
  eq_of_ring_hom_lem_12 f _

theorem eq_of_ring_hom_lem_207 (f : R →+* S) (x : σ.AuxInd2 → R) (c : σ.Γ) (s : σ.aux_sym_4509) :
    aux_sym_1845 (fun l => f (x l)) c s = (aux_sym_1845 x c s).map (mapRingHom f) :=
  eq_of_ring_hom_lem_62 f _

theorem of_poly_ring_hom_lem_16 (f : R →+* S) (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.auxDef_9070 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.auxDef_9070 N c d q).map (mapRingHom f) :=
  of_poly_ring_hom_lem_36 f d q _ _ _

theorem of_poly_ring_hom_lem_34 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) :
    σ.polyDef_147 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.polyDef_147 G N c).map (mapRingHom f) := by
  rw [polyDef_147, polyDef_147, derivative_map, of_poly_ring_hom_lem_16]

theorem of_poly_ring_hom_lem_7 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) :
    σ.polyDef_168 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.polyDef_168 G N c).map (mapRingHom f) :=
  of_poly_ring_hom_lem_12 f _ _ _

theorem aux_lem_8755 (j : σ.AuxInd2 → ι) (c : σ.Γ) : AuxNs5742 fun _ _ x => aux_sym_4716 (fun l => x (j l)) c :=
  fun _ _ _ _ f x => eq_of_ring_hom_lem_14 f (fun l => x (j l)) c

theorem aux_lem_13098 (j : σ.AuxInd2 → ι) (c : σ.Γ) (s : σ.aux_sym_4509) :
    AuxNs5742 fun _ _ x => aux_sym_1845 (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => eq_of_ring_hom_lem_207 f (fun l => x (j l)) c s

theorem aux_lem_21840 {E : polyDef_54 ι} {N : σ.aux_sym_4509 → polyDef_54 ι} (hN : ∀ s, AuxNs5742 (N s))
    (hE : AuxNs5742 E) (c : σ.Γ) (d : ℕ) : AuxNs5742 fun R _ x => σ.auxDef_9070 (fun s => N s R x) c d (E R x) :=
  AuxNs5742.aux_decl_932 hE (hN _) (hN _) (hN _) d

theorem aux_lem_10501 {G : σ.Γ → polyDef_54 ι} {N : σ.aux_sym_4509 → polyDef_54 ι} (hG : ∀ c, AuxNs5742 (G c))
    (hN : ∀ s, AuxNs5742 (N s)) (c : σ.Γ) :
    AuxNs5742 fun R _ x => σ.polyDef_147 (fun c => G c R x) (fun s => N s R x) c :=
  aux_lem_21840 hN (hG c).aux_lem_224 c _

theorem aux_lem_30975 {G : σ.Γ → polyDef_54 ι} {N : σ.aux_sym_4509 → polyDef_54 ι} (hG : ∀ c, AuxNs5742 (G c))
    (hN : ∀ s, AuxNs5742 (N s)) (c : σ.Γ) :
    AuxNs5742 fun R _ x => σ.polyDef_168 (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).aux_decl_533 (hN _) (hN _)

theorem aux_lem_13298 (j : σ.AuxInd2 → ι) : aux_sym_223 fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, AuxNs5742 fun _ _ x => aux_sym_4716 (fun l => x (j l)) c := aux_lem_8755 j
  have hN : ∀ s, AuxNs5742 fun _ _ x => polyDef_198 (fun l => x (j l)) s := fun s => aux_lem_13098 j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (aux_sym_4716 (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => poly_lem_7 _ c
  have aux_sym_10215 := aux_lem_10501 hG hN
  have hwr := aux_lem_30975 hG hN
  have irred := aux_sym_223.forall' fun c => aux_sym_223.aux_lem_441 (fun a q => j (.irred c a q)) fun a =>
    ((hG c).aux_decl_533 (hG c).aux_lem_224 (AuxNs5742.aux_decl_703 _ a)).of_poly_lem_4 (hG c) (hm c)
  have unit := aux_sym_223.forall' fun c => aux_sym_223.aux_sym_148 (hG c)
    (((aux_lem_13098 j c (σ.s c 0)).mul (AuxNs5742.aux_decl_762 fun q => j (.unit c q))).aux_sym_60
      ((hG c).aux_lem_224.pow (4 * σ.auxDef_1669 + 1))) (hm c)
  have nonzero := aux_sym_223.forall' fun c => aux_sym_223.aux_lem_441 (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (aux_sym_10215 c)).of_poly_lem_4 (hG σ.aux_decl_918) (hm σ.aux_decl_918)
  have aux_sym_5966 := aux_sym_223.aux_sym_148 (hG σ.aux_decl_918)
    ((hN (σ.s σ.aux_decl_918 1)).aux_sym_60 (AuxNs5742.poly_lem_141.mul (hN (σ.s σ.aux_decl_918 0)))) (hm σ.aux_decl_918)
  have aux_sym_10859 := aux_sym_223.aux_sym_148 (hG σ.aux_decl_918)
    ((hN (σ.s σ.aux_decl_918 2)).aux_sym_60 (AuxNs5742.poly_lem_15.mul (hN (σ.s σ.aux_decl_918 0)))) (hm σ.aux_decl_918)
  have eqn := aux_sym_223.forall' fun c =>
    aux_sym_223.aux_sym_148 (hG σ.aux_decl_918) (aux_lem_21840 hN (hG c) c σ.auxDef_1669) (hm σ.aux_decl_918)
  have transition := aux_sym_223.forall' fun c => aux_sym_223.forall' fun s => aux_sym_223.aux_sym_148 (hG σ.aux_decl_918)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.auxDef_1669 + 2)).mul ((aux_sym_10215 c).pow σ.auxDef_1669)).pow (σ.wt s))).aux_sym_60
      ((aux_lem_21840 hN (aux_lem_13098 j c s) c (σ.wt s * σ.auxDef_1669 ^ 2)).mul
        (((hwr c).mul ((hG σ.aux_decl_918).aux_lem_224.pow (σ.auxDef_1669 - 1))).pow (σ.wt s))))
    (hm σ.aux_decl_918)
  have cover := aux_sym_223.forall' fun b => aux_sym_223.forall' fun i => aux_sym_223.aux_sym_148 (hG σ.aux_decl_918)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.auxDef_1669 + 1)).aux_sym_60 (AuxNs5742.aux_sym_39 Finset.univ fun b' _ =>
      (aux_lem_21840 hN (AuxNs5742.aux_decl_762 fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.auxDef_1669 + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (aux_sym_10215 (σ.base b')))))
    (hm σ.aux_decl_918)
  have inf := aux_sym_223.aux_sym_148 (hG σ.aux_decl_918) (((hN (σ.s (σ.base 1) 0)).pow 19).aux_sym_60
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.aux_decl_918 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.aux_decl_918 0)).pow 8).mul
        ((hG σ.aux_decl_918).aux_lem_224.pow (4 * σ.auxDef_1669)))))) (hm σ.aux_decl_918)
  refine (irred.aux_decl_400 (unit.aux_decl_400 (nonzero.aux_decl_400 (aux_sym_5966.aux_decl_400 (aux_sym_10859.aux_decl_400 (eqn.aux_decl_400 (transition.aux_decl_400
    (cover.aux_decl_400 inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ => ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩,
    fun ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ => ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩⟩

theorem aux_lem_18147 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.aux_sym_4509) (j : σ.AuxInd2 → ι)
    (l : α → auxDef_43 d → ι) : aux_sym_223 fun _ _ x => AuxNs348 (fun v => x (j v)) f fun a q => x (l a q) :=
  aux_sym_223.aux_lem_441 l fun a =>
    (aux_lem_13098 j _ (f a)).of_poly_lem_4 (aux_lem_8755 j _) fun _ _ _ => poly_lem_7 _ _

theorem Core.map {x : σ.AuxInd2 → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (aux_lem_13298 (ι := σ.AuxInd2) id).map f h

theorem AuxNs348.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.AuxInd2 → R} {e : α → σ.aux_sym_4509}
    {L : α → auxDef_43 d → R} (h : AuxNs348 x e L) (f : R →+* S) :
    AuxNs348 (fun l => f (x l)) e fun a q => f (L a q) :=
  (aux_lem_18147 (ι := σ.AuxInd2 ⊕ α × auxDef_43 d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end AuxNs38

namespace AuxNs4401

variable {β : AuxNs4401 σ}

private theorem coeff_sum_lt_lem (y : β.CoeffInd → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem poly_lem_52 (y : β.CoeffInd → R) : (polyCoeffSumDef_2 y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact coeff_sum_lt_lem y

theorem poly_eq_lem_63 [Nontrivial R] (y : β.CoeffInd → R) : (polyCoeffSumDef_2 y).natDegree = β.d := by
  rw [polyCoeffSumDef_2, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact coeff_sum_lt_lem y

theorem eq_of_ring_hom_lem_428 (f : R →+* S) (y : β.CoeffInd → R) :
    polyCoeffSumDef_2 (fun l => f (y l)) = (polyCoeffSumDef_2 y).map f := by
  simp only [polyCoeffSumDef_2, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem aux_lem_22231 (j : β.CoeffInd → ι) : AuxNs5742 fun _ _ x => C (polyCoeffSumDef_2 fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, eq_of_ring_hom_lem_428]

private theorem aux_lem_15548 (j : β.CoeffInd → ι) (i : Fin β.r) :
    AuxNs5742 fun _ _ x => C (polyCoeffSumDef_2 (fun l => x (j l)) - C (auxDef_7728 (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, eq_of_ring_hom_lem_428, Polynomial.map_C]
  rfl

private theorem aux_lem_4656 (j : β.CoeffInd → ι) :
    AuxNs5742 fun _ _ x => C (derivative (polyCoeffSumDef_2 fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, eq_of_ring_hom_lem_428, derivative_map]

theorem aux_lem_1444 (j : σ.AuxInd2 → ι) (j' : β.CoeffInd → ι) :
    aux_sym_223 fun _ _ x => AuxNs364 (fun l => x (j' l)) fun l => x (j l) := by
  have hG := AuxNs38.aux_lem_8755 j σ.aux_decl_918
  have hN : ∀ s, AuxNs5742 fun _ _ x => AuxNs38.polyDef_198 (fun l => x (j l)) s := fun s => AuxNs38.aux_lem_13098 j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (AuxNs38.polyDef_45 fun l => x (j l)).Monic :=
    fun _ _ _ => AuxNs38.poly_lem_7 _ _
  have eta := aux_sym_223.aux_sym_148 hG (((AuxNs5742.aux_decl_100 Finset.univ fun i _ => aux_lem_15548 j' i).mul
    ((hN (σ.s σ.aux_decl_918 0)).pow β.m)).aux_sym_60
    ((hN β.eta).mul ((aux_lem_4656 j').mul (hG.aux_lem_224.pow σ.auxDef_1669)))) hm
  have factor := aux_sym_223.forall' fun i => aux_sym_223.forall' fun e => aux_sym_223.aux_sym_148 hG
    (((aux_lem_15548 j' i).mul (hN (β.bot i e))).aux_sym_60 ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have aux_sym_1393 := aux_sym_223.forall' fun i => aux_sym_223.aux_sym_148 hG (((hN (σ.s σ.aux_decl_918 0)).pow β.M).aux_sym_60
    (((aux_lem_15548 j' i).mul (hN (β.fld_1839 i))).add (AuxNs5742.aux_sym_39 Finset.univ fun e _ =>
      (hN (β.fld_410 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : aux_sym_223 fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (auxDef_7728 (fun l => x (j' l)) a - auxDef_7728 (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine aux_sym_223.forall' fun a => aux_sym_223.forall' fun b => ?_
    by_cases hab : a = b
    · exact (aux_sym_223.aeval_of_mvpoly_lem 0 0).congr fun _ _ _ => by simp [hab]
    · refine (aux_sym_223.aeval_of_mvpoly_lem ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, auxDef_7728]
  refine (eta.aux_decl_400 (factor.aux_decl_400 (aux_sym_1393.aux_decl_400 inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem AuxNs364.map {x : σ.AuxInd2 → R} {y : β.CoeffInd → R} (h : AuxNs364 y x) (f : R →+* S) :
    AuxNs364 (fun l => f (y l)) fun l => f (x l) :=
  (aux_lem_1444 (ι := σ.AuxInd2 ⊕ β.CoeffInd) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end AuxNs4401

end aux_sym_5167.aux_sym_3096
