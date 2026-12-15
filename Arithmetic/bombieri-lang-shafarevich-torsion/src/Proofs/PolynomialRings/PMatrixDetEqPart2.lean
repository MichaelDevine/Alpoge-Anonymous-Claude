import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.KNormNeZeroPart2
import Proofs.PolynomialRings.BMvpolyPolyEqPart2
import Proofs.AbelianHeights.CAbelianHeightsEq
set_option autoImplicit false

namespace MatrixLinearNs2554.M.P
end MatrixLinearNs2554.M.P
namespace CoreArithmeticNs1970.M.P
open MatrixLinearNs2554 MatrixLinearNs2554.M.P
variable [MatrixLinearNs16]
open MvPolynomial IntermediateField ArtinGaloisNs3042 MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm PolynomialRingsNs1172.B.Z CoreArithmeticNs1970.M.K
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def matrix_det_eq_lem (u : WittSubspaceNs304 (N + 1) d → R) : ArtinGaloisNs1316 N R := ∑ μ : WittSubspaceNs304 (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (norm_ne_zero_of_deriv_inj_lem μ).tail (u μ)
theorem mvpoly_poly_eq_lem_2068 (u : WittSubspaceNs304 (N + 1) d → K) : polynomialRingsDef_188 (matrixLinearDef_1116 u) = matrix_det_eq_lem u := sum_eq_lem_2586 u
theorem mvpoly_poly_coeff_eq_lem_228 (φ : R →+* A) (u : WittSubspaceNs304 (N + 1) d → R) : MvPolynomial.map φ (matrix_det_eq_lem u) = matrix_det_eq_lem (φ ∘ u) := by
  simp only [matrix_det_eq_lem, map_sum, map_monomial, Function.comp]
theorem coeff_eq_of_sum_lem_8 (u : WittSubspaceNs304 (N + 1) d → R) {μ : WittSubspaceNs304 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (matrix_det_eq_lem u).coeff (norm_ne_zero_of_deriv_inj_lem μ).tail = u μ :=
  coeff_sum_mem_lem_64 _ (fun μ : WittSubspaceNs304 (N + 1) d => (norm_ne_zero_of_deriv_inj_lem μ).tail) u sum_eq_lem_1150 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem mvpoly_poly_eq_lem_818 [Algebra R A] (u : WittSubspaceNs304 (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (matrix_det_eq_lem u) = eval w (matrix_det_eq_lem (algebraMap R A ∘ u)) := by
  rw [← mvpoly_poly_coeff_eq_lem_228, eval_map, aeval_def]
def up (a : WittSubspaceNs304 (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : WittSubspaceNs304 (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem polynomial_rings_le_lem_936 (v : τ → A) (a : WittSubspaceNs304 (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (matrix_det_eq_lem (v ∘ a)) := by
  simp only [up, matrix_det_eq_lem, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem polynomial_rings_le_lem_1166 (a : WittSubspaceNs304 (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : Bounded2 (T 5 g) (up a b) := by
  refine mvpoly_poly_eq_lem_672 ((matrixLinearDef_486 τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 _) ((matrixLinearDef_486 τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    mvpoly_poly_eq_lem_672 ((matrixLinearDef_486 τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (mvpoly_poly_eq_lem_126 (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .coreArithmeticDef_56 (l.trans (core_arithmetic_le_lem_3080 0 g))
  refine tensorLiouvilleDef_134 4 0 (.add (.add .abelian_heights_le_lem_14 (.mul (.core_arithmetic_le_lem_78 (Finset.card_fin _).le (.add (x h) .abelian_heights_le_lem_14)) (x h'))) (.core_arithmetic_le_lem_78 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .abelian_heights_le_lem_14) (.add (x h) .abelian_heights_le_lem_14))))
  simp
theorem mvpoly_poly_ne_zero_lem_320 {v : τ → L} {v' : τ → F} (h : Specialises v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : Specialises x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← mvpoly_poly_eq_lem_1986]; ring,
        by simp only [map_add, map_mul, ← a2, ← polynomial_rings_eq_lem_4406]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← mvpoly_poly_eq_lem_1986]; ring, by simp only [map_mul, aeval_X, ← a2, ← polynomial_rings_eq_lem_4406]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem sum_eq_lem_2100 (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem abs_sum_eq_lem_10 [Algebra K L] {v : τ → K} {v' : τ → F} (h : Specialises v v') (u : WittSubspaceNs304 (N + 1) d → τ) {μ : WittSubspaceNs304 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : ArtinGaloisNs1316 N K, aeval w P = 0 → matrix_det_eq_lem (v ∘ u) ∣ P)
    (z : eval w' (matrix_det_eq_lem (v' ∘ u)) = 0) : Specialises (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := polynomial_rings_eq_lem_2672 _ K ε.kerLift N (matrix_det_eq_lem fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((coeff_eq_of_sum_lem_8 _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [mvpoly_poly_coeff_eq_lem_228, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, sum_eq_lem_2100, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, sum_eq_lem_2100, eval₂_mul, ← eval_map, mvpoly_poly_coeff_eq_lem_228, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem inj_eq_lem_154 (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem polynomial_rings_prop_of_inj_lem_20 {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem matrix_linear_exists_of_poly_lem [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : WittSubspaceNs304 (N + 1) d → K) {μ : WittSubspaceNs304 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (matrix_det_eq_lem u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (matrix_det_eq_lem u)) fun z => by
    have := finSuccEquiv_coeff_coeff (norm_ne_zero_of_deriv_inj_lem μ).tail.tail (matrix_det_eq_lem u) ((norm_ne_zero_of_deriv_inj_lem μ).tail 0)
    rw [Finsupp.cons_tail, coeff_eq_of_sum_lem_8 _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (polynomial_rings_eq_lem_3774 _ _).symm.trans h⟩
theorem ArtinGaloisStruct2 (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem polynomial_rings_prop_lem_142 [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : AlgOfSize g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← mvpoly_poly_supp_le_lem_98, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← polynomial_rings_eq_of_mvpoly_poly_lem_1084]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (mvpoly_poly_supp_le_lem_98 _ a))
def IsSumEqZeroPred24 (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem matrix_linear_eq_of_finrank_lem {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, AlgOfSize g (c ∘ fun t => some (.inl t)) (b l)) (u : WittSubspaceNs304 (N + 1) d → Fin s) {μ : WittSubspaceNs304 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ IsSumEqZeroPred24 q N) (matrix_det_eq_lem (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (polynomial_rings_prop_lem_142 (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (polynomial_rings_prop_of_inj_lem_20 i (Set.range fun t => some (.inl t)) (f := IsSumEqZeroPred24 q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [IsSumEqZeroPred24]) (by simp [IsSumEqZeroPred24]))) (matrix_det_eq_lem fun m' => ⟨b (u m'), m _⟩) ((mvpoly_poly_eq_lem_818 _ _).trans z)
  have o := coeff_eq_of_sum_lem_8 (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem matrix_linear_le_lem_4 {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.ConvexMeasureNs1988 g (β ∘ S) β) (u : WittSubspaceNs304 (N + 1) d → Fin s) {μ : WittSubspaceNs304 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (matrix_det_eq_lem (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    AlgOfSize (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine polynomial_rings_le_lem_1924 ?_ (tensorLiouvilleDef_134 5 5 (C.abelian_heights_eq_lem_440 (a := T 5 g) (.add (j := 0) (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14)))
  choose H H0 CoreArithmeticNs2000 MatrixLinearNs2648 using f.2.2
  have c := f.2.1
  have t := core_arithmetic_le_lem_3080 5 g
  have t' : 65536 ≤ T 5 g := core_arithmetic_le_lem_6122 5 g
  have ub := polynomial_rings_le_lem_1166 (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ IsSumEqZeroPred24 q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ IsSumEqZeroPred24 q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    inj_eq_lem_154 _ _ _
  obtain ⟨m, m0, coreArithmeticDef_2492, polynomial_rings_mem_lem_312⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [core_arithmetic_le_lem_1694 ▸ mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) mvpoly_poly_eq_lem_1986) (by omega), y2 ▸ ub, h_val_hyp_172 l ▸ mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (CoreArithmeticNs2000 l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := matrix_linear_eq_of_finrank_lem i (fun l => ⟨H l, H0 l, CoreArithmeticNs2000 l, by rw [← k, ← h_val_hyp_172]; exact r _⟩) u e ((polynomial_rings_le_lem_936 (Sum.elim c b) (.inr ∘ u) (.inl ∘ IsSumEqZeroPred24 q N)).symm.trans (y2 ▸ r _))
      simpa [core_arithmetic_le_lem_1694, this] using r none)
  refine ⟨m, m0, coreArithmeticDef_2492, polynomial_rings_mem_lem_312 L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [core_arithmetic_le_lem_1694, o]
  · rw [y2, polynomial_rings_le_lem_936]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [h_val_hyp_172, k]; exact MatrixLinearNs2648 l

end
end CoreArithmeticNs1970.M.P
