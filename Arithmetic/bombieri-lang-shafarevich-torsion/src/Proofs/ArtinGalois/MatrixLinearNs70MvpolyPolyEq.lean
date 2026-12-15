import Proofs.ArtinGalois.MatrixLinearNs70MatrixLinearNs98
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs70
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs
noncomputable section
variable {σ : CoreArithmeticNs3364}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem mvpoly_poly_eq_lem_1138 [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : MatrixLinearNs98 a (MatrixLinearNs98 b x) = x :=
  funext fun j => (artin_galois_eq_of_mvpoly_poly_lem_376 b x (a j)).trans (by rw [h, aeval_X])
theorem mvpoly_poly_eq_lem_2148 (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (artin_galois_eq_of_mvpoly_poly_lem_376 a b G).symm.trans (by rw [show MatrixLinearNs98 a b = X from funext h, aeval_X_left_apply])
theorem artin_galois_prop_of_mvpoly_poly_lem_56 (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem artin_galois_eq_of_mvpoly_poly_lem_266 (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (artin_galois_prop_of_mvpoly_poly_lem_56 h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem artin_galois_eq_zero_lem_316 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : MatrixLinearNs98 b (c • x) = c • MatrixLinearNs98 b x := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_38 h, pow_one]
theorem mvpoly_poly_submodule_eq_zero_lem_2 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : MatrixLinearNs98 b (0 : τ → L) = 0 := by
  simpa using artin_galois_eq_zero_lem_316 h (0 : L) 0
theorem submodule_mem_of_mvpoly_poly_lem_2 [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem val_le_of_submodule_lem_12 [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ valDef_34 O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact CoreArithmeticNs3364.val_exists_lem_64 O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure ArtinGaloisNs2120 (D : ArtinGaloisNs2300 σ) where
  (a b F : Fin (D.M + 1) → ArtinGaloisNs1316 D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  matrixLinearDef_184 : ∀ j, bind₁ b (a j) = X j
  poly_prop_of_coeff_lem_4 : ∀ j, bind₁ a (b j) = X j
  mvpoly_poly_tot_deg_exists_lem_18 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArtinGaloisNs2632 (x j)) → ∀ j, ArtinGaloisNs2632 (MatrixLinearNs98 a x j)
  IsCoreArithmeticEqPred2272 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArtinGaloisNs2632 (x j)) → ∀ j, ArtinGaloisNs2632 (MatrixLinearNs98 b x j)
  I : Ideal (ArtinGaloisNs1316 D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace ArtinGaloisNs2120
variable {D : ArtinGaloisNs2300 σ} (h : ArtinGaloisNs2120 D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem artin_galois_eq_zero_lem_708 (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (MatrixLinearNs98 h.a x) G = 0 := fun G g =>
  (artin_galois_eq_of_mvpoly_poly_lem_376 _ _ G).trans (hx _ ((h.hI _).2 (by rwa [mvpoly_poly_eq_lem_2148 h.matrixLinearDef_184])))
theorem artin_galois_eq_zero_lem_322 (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (MatrixLinearNs98 h.b x) G = 0 := fun G g =>
  (artin_galois_eq_of_mvpoly_poly_lem_376 _ _ G).trans (hx _ ((h.hI _).1 g))
theorem sum_eq_lem_20 (hx : ∀ G ∈ D.I, aeval x G = 0) : MatrixLinearNs98 h.F (MatrixLinearNs98 h.b x) = algebraMap σ.Q L h.c • MatrixLinearNs98 h.b (MatrixLinearNs98 D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← artin_galois_eq_of_mvpoly_poly_lem_376, ← artin_galois_eq_of_mvpoly_poly_lem_376, sub_eq_zero] at this
  exact this
theorem artin_galois_eq_lem_4406 (hx : ∀ G ∈ h.I, aeval x G = 0) : MatrixLinearNs98 h.a (MatrixLinearNs98 h.F x) = algebraMap σ.Q L h.c • MatrixLinearNs98 D.F (MatrixLinearNs98 h.a x) := by
  have := h.sum_eq_lem_20 (h.artin_galois_eq_zero_lem_708 hx)
  rw [mvpoly_poly_eq_lem_1138 h.poly_prop_of_coeff_lem_4] at this
  rw [this, artin_galois_eq_zero_lem_316 h.ha, mvpoly_poly_eq_lem_1138 h.matrixLinearDef_184]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (artin_galois_eq_of_mvpoly_poly_lem_266 h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem combinatorics_graph_exists_lem_4 : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← artin_galois_eq_of_mvpoly_poly_lem_376, ← artin_galois_eq_of_mvpoly_poly_lem_376, h.sum_eq_lem_20 fun G => (e G).2]
  exact artin_galois_eq_zero_of_mvpoly_poly_lem_26 h.hom (h.artin_galois_eq_zero_lem_322 fun G g => (artin_galois_eq_of_mvpoly_poly_lem_376 _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : CoreArithmeticNs228 σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := matrix_linear_le_lem_32 (h.F j) i
  prop_fld_1646 i j := mvpoly_poly_supp_eventually_lem_4 (h.hF j) i
  F := h.F
  lim _ := mvpoly_poly_supp_eventually_lem_12 _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.combinatorics_graph_exists_lem_4
  nd x hx z := by
    have e := h.artin_galois_eq_lem_4406 hx
    rw [show MatrixLinearNs98 h.F x = 0 from z, mvpoly_poly_submodule_eq_zero_lem_2 h.ha] at e
    rw [← mvpoly_poly_eq_lem_1138 h.poly_prop_of_coeff_lem_4 x, D.nd _ (h.artin_galois_eq_zero_lem_708 hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), mvpoly_poly_submodule_eq_zero_lem_2 h.hb]
theorem artin_galois_eq_zero_lem_970 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : MatrixLinearNs98 h.a x ∈ D.P :=
  artin_galois_mem_lem_72 D.toCoreArithmeticNs228 h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.artin_galois_eq_lem_4406 v⟩) hx
    (fun z => hx.1 (by rw [← mvpoly_poly_eq_lem_1138 h.poly_prop_of_coeff_lem_4 x, show MatrixLinearNs98 h.a x = 0 from z]; exact mvpoly_poly_submodule_eq_zero_lem_2 h.hb)) (h.artin_galois_eq_zero_lem_708 hx.2.1) (h.mvpoly_poly_tot_deg_exists_lem_18 x hx.2.2.1)
theorem artin_galois_eq_zero_lem_826 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : MatrixLinearNs98 h.b x ∈ h.pre.P :=
  artin_galois_mem_lem_72 h.pre D.toCoreArithmeticNs228 h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.sum_eq_lem_20 v).symm⟩) hx
    (fun z => hx.1 (by rw [← mvpoly_poly_eq_lem_1138 h.matrixLinearDef_184 x, show MatrixLinearNs98 h.b x = 0 from z]; exact mvpoly_poly_submodule_eq_zero_lem_2 h.ha)) (h.artin_galois_eq_zero_lem_322 hx.2.1) (h.IsCoreArithmeticEqPred2272 x hx.2.2.1)
theorem convex_measure_mem_lem_12 {x : Fin (D.M + 1) → σ.Q} (hx : MatrixLinearNs98 h.a x ∈ D.P) : x ∈ h.pre.P := mvpoly_poly_eq_lem_1138 h.poly_prop_of_coeff_lem_4 x ▸ h.artin_galois_eq_zero_lem_826 hx
def matrix_linear_eq_lem_14106 : ArtinGaloisNs2300 σ where
  toCoreArithmeticNs228 := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, mvpoly_poly_eq_lem_2148 h.matrixLinearDef_184 G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  artin_galois_exists_of_submodule_lem x hx := by
    obtain ⟨e, he⟩ := D.artin_galois_exists_of_submodule_lem _ (h.artin_galois_eq_zero_lem_970 hx)
    refine ⟨e * h.c⁻¹, h.convex_measure_mem_lem_12 ?_⟩
    have := (artin_galois_eq_zero_lem_316 h.ha (e * h.c⁻¹) (MatrixLinearNs98 h.F x)).trans (congrArg _ (h.artin_galois_eq_lem_4406 hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (artin_galois_prop_of_mvpoly_poly_lem_56 h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.artin_galois_eq_zero_lem_826 hx, fun y => z ((artin_galois_eq_of_mvpoly_poly_lem_376 h.b x G).symm.trans y)⟩
theorem tendsto_eq_lem_400 (c : D.IsMatrixLinearExistsPred170) : h.matrix_linear_eq_lem_14106.IsMatrixLinearExistsPred170 := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu core_arithmetic_eq_lem_15176 => ?_⟩
  · exact (mvpoly_poly_eq_lem_2148 h.poly_prop_of_coeff_lem_4 G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (artin_galois_prop_of_mvpoly_poly_lem_56 h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (MatrixLinearNs98 h.a x)) := fun j =>
    congrFun (mvpoly_poly_eq_lem_1138 h.poly_prop_of_coeff_lem_4 x) j ▸ submodule_mem_of_mvpoly_poly_lem_2 (h.hb j) (MatrixLinearNs98 h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => submodule_mem_of_mvpoly_poly_lem_2 (h.ha j) x) (c.2 L (MatrixLinearNs98 h.a x) (le_antisymm (fun G g => ?_)
    (h.artin_galois_eq_zero_lem_708 e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (core_arithmetic_eq_lem_15176 O o).trans (Finset.sup_le fun j _ => val_le_of_submodule_lem_12 o (s j)))
  · exact mvpoly_poly_eq_lem_2148 h.matrixLinearDef_184 G ▸ (h.hI _).1 (e.le ((artin_galois_eq_of_mvpoly_poly_lem_376 h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (MatrixLinearNs98 h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end ArtinGaloisNs2120

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (D : ArtinGaloisNs2300 σ) (a b : Fin (D.M + 1) → ArtinGaloisNs1316 D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (matrixLinearDef_184 : ∀ j, bind₁ b (a j) = X j) (poly_prop_of_coeff_lem_4 : ∀ j, bind₁ a (b j) = X j)
    (mvpoly_poly_tot_deg_exists_lem_18 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArtinGaloisNs2632 (x j)) → ∀ j, ArtinGaloisNs2632 (MatrixLinearNs98 a x j))
    (IsCoreArithmeticEqPred2272 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArtinGaloisNs2632 (x j)) → ∀ j, ArtinGaloisNs2632 (MatrixLinearNs98 b x j)) : ∃ h : ArtinGaloisNs2120 D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, matrixLinearDef_184, poly_prop_of_coeff_lem_4, mvpoly_poly_tot_deg_exists_lem_18, IsCoreArithmeticEqPred2272, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => artin_galois_prop_of_mvpoly_poly_lem_56 ha (by
    have := (hb j).aeval D.F (artin_galois_eq_lem_1890 D.toCoreArithmeticNs228)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [mvpoly_poly_eq_lem_2148 matrixLinearDef_184, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end MatrixLinearNs2160.MatrixLinearNs70
