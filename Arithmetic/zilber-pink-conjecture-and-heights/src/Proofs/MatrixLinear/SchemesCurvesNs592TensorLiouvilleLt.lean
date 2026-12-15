import Proofs.SchemesCurves.SchemesCurvesNs592CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}
variable {φ : A →+* A} {u : CoreArithmeticNs1920 n A}

open Classical in
def IsTensorLiouvilleLtPred (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (g : CoreArithmeticNs1920 n A) : CoreArithmeticNs1920 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem combinatorics_graph_iff_lem_384 : IsTensorLiouvilleLtPred H Λ g = 0 ↔ g ∈ PolynomialRingsNs1658 H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem matrix_eq_lem_1362 (f : A →+* B) : IsTensorLiouvilleLtPred H Λ (g.map f) = (IsTensorLiouvilleLtPred H Λ g).map f := Matrix.ext fun _ _ => by simp [IsTensorLiouvilleLtPred, apply_ite f]
theorem abs_eq_lem_1280 (f : A →+* B) (i : Fin n) : (Pi.single i 1 : IsPolynomialRingsEqPred490 n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def convexMeasureDef_40 (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (A : Type) [CommRing A] (g : CoreArithmeticNs1920 n A) : Option (Option (Fin n)) → CoreArithmeticNs1920 n A
  | none => IsTensorLiouvilleLtPred H Λ g
  | some none => gᵀ * matrix_linear_mem_lem_2370 H.L A * g - matrix_linear_mem_lem_2370 H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem matrix_abs_iff_lem (f : A →+* B) (s) : convexMeasureDef_40 H Λ B (g.map f) s = (convexMeasureDef_40 H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact matrix_eq_lem_1362 f
  · rw [convexMeasureDef_40, convexMeasureDef_40, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ideal_matrix_prime_exists_lem, transpose_map]
  · rw [convexMeasureDef_40, convexMeasureDef_40, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, abs_eq_lem_1280 f, linear_recurrence_eq_lem_50, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132]
theorem det_iff_lem_16 (γ : MatrixLinearNs2206 H A) : (∀ s, convexMeasureDef_40 H Λ A g s = 0) ↔ IsArtinGaloisNeZeroPred6 H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, MatrixLinearNs1452.polynomial_rings_prop_lem_102 fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    core_arithmetic_iff_lem_672.1 (combinatorics_graph_iff_lem_384.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.matrix_linear_mem_lem_2370
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [combinatorics_graph_iff_lem_384.2 (core_arithmetic_iff_lem_672.2 a.2), sub_eq_zero.2 (L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.1.2 (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))), sub_eq_zero.2 (a.1.2 _)]
def coreArithmeticDef_430 (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (A : Type) [CommRing A] (g : CoreArithmeticNs1920 n A) : Option (Fin n) → CoreArithmeticNs1920 n A
  | none => IsTensorLiouvilleLtPred H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem matrix_abs_eq_lem_20 (f : A →+* B) (s) : coreArithmeticDef_430 H Λ B (g.map f) s = (coreArithmeticDef_430 H Λ A g s).map f := by
  rcases s with _ | i
  · exact matrix_eq_lem_1362 f
  · rw [coreArithmeticDef_430, coreArithmeticDef_430, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, abs_eq_lem_1280 f, linear_recurrence_eq_lem_50,
      matrix_sum_eq_lem_132, matrix_sum_eq_lem_132]
theorem matrix_abs_eq_lem_24 (s) : coreArithmeticDef_430 H Λ A (g + g') s = coreArithmeticDef_430 H Λ A g s + coreArithmeticDef_430 H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [coreArithmeticDef_430, IsTensorLiouvilleLtPred, ite_add_ite]
  · simp only [coreArithmeticDef_430, add_mulVec, L.matrix_linear_eq_lem_7480]; noncomm_ring
theorem matrix_abs_iff_lem_8 (π : A) (s) : coreArithmeticDef_430 H Λ A (π • g) s = π • coreArithmeticDef_430 H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [coreArithmeticDef_430, IsTensorLiouvilleLtPred]
  · simp only [coreArithmeticDef_430, smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem matrix_linear_iff_lem_636 (γ : MatrixLinearNs2206 H A) : (∀ s, coreArithmeticDef_430 H Λ A g s = 0) ↔ ∃ y ∈ MatrixLinearNs1452.submoduleDef_222 H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.toArtinGaloisNs636.tot_deg_ne_zero_lem_2 fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.toArtinGaloisNs636.coreArithmeticDef_100 (combinatorics_graph_iff_lem_384.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [combinatorics_graph_iff_lem_384.2 (MatrixLinearNs1452.submodule_eq_zero_lem_20 a), sub_eq_zero.2 (L.matrix_linear_eq_lem_4996 _ _)]
theorem convex_measure_prop_lem_8 {π : A} (z : π * π = 0) : IsArtinGaloisNeZeroPred6 H Λ (1 + π • g) ↔ ∀ s, coreArithmeticDef_430 H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      coreArithmeticDef_430 H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_smul_comm, z, zero_smul]
    rw [coreArithmeticDef_430, add_mulVec, one_mulVec, L.matrix_linear_eq_lem_7480, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : CoreArithmeticNs1920 n A) ∈ PolynomialRingsNs1658 H A Λ := core_arithmetic_iff_lem_672.2 linear_recurrence_eq_lem_854.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    MatrixLinearNs1452.polynomial_rings_prop_lem_102 fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, core_arithmetic_iff_lem_672.1 (add_mem o (combinatorics_graph_iff_lem_384.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [combinatorics_graph_iff_lem_384.2 ((Submodule.add_mem_iff_right _ o).1 (core_arithmetic_iff_lem_672.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem submodule_eq_lem_274 : IsMatrixSumEqPred2 p 0 0 g = g := by simp [IsMatrixSumEqPred2]
theorem witt_subspace_eq_lem_2858 : IsMatrixSumEqPred2 p k 1 g = 1 + (p : A) ^ k • g := by simp [IsMatrixSumEqPred2]
theorem matrix_linear_iff_lem_626 (P : MatrixLinearNs1720 p A) : IsArtinGaloisNeZeroPred6 H Λ ((IsMatrixSumEqPred2 p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, coreArithmeticDef_430 H Λ _ (g.map (mk (polynomial_rings_eq_lem_4420 p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [matrix_iff_lem_104, witt_subspace_eq_lem_2858, convex_measure_prop_lem_8 (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [matrix_abs_iff_lem_8, matrix_abs_eq_lem_20, matrix_abs_eq_lem_20, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((ideal_matrix_iff_lem_2 P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem PrimeStruct136 (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) (hp : p.Prime) (γ : MatrixLinearNs2206 H A) (P : MatrixLinearNs1720 p A) (l : Lift p φ) (a : IsArtinGaloisNeZeroPred6 H Λ u) (o : LinearRecurrenceNatNs8 p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : CoreArithmeticNs1920 n B), CoreArithmeticNs1946 p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := ideal_matrix_iff_lem.1 o
  rw [← witt_subspace_eq_lem_2858] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, coreArithmeticDef_430 H Λ T (w.map y) s = 0 := fun y z s =>
    (matrix_abs_eq_lem_20 (g := w.map (mk (polynomial_rings_eq_lem_4420 p A))) (Ideal.Quotient.lift _ y (core_arithmetic_eq_zero_lem_70 z y)) s).trans (by
      rw [(matrix_linear_iff_lem_626 P).1 (polynomial_rings_prop_lem_392 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (coreArithmeticDef_430 H Λ) (fun _ _ _ _ f _ => matrix_abs_eq_lem_20 f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => ideal_matrix_iff_lem.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => matrix_linear_iff_lem_626) (fun T _ => by simpa using core_arithmetic_eq_lem_17228)
    fun F _ _ f z => ?_
  · rw [matrix_prime_eq_lem_4, mul_one, matrix_abs_eq_lem_24, h, x y z, add_zero]
  · rw [matrix_iff_lem_104]; simp only [witt_subspace_eq_lem_2858, matrix_prime_eq_lem_4, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (matrix_linear_iff_lem_636 (γ.map f)).1 (x f z)
  choose t ht using fun i => sum_ne_zero_lem_72 hp (y i)
  refine ⟨_, (matrix_linear_iff_lem_636 (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [witt_subspace_eq_lem_2858, z] using one_mem _⟩
  rw [matrix_prime_eq_lem_4, mul_one, e]
  exact (congrArg (· + _) (matrix_sum_eq_lem_132 (core_arithmetic_eq_lem_3584 hp z) t).symm).trans ((L.matrix_linear_eq_lem_7480 _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def SchemesCurvesNs922 (H : ArtinGaloisNs1828 n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem artin_galois_prop_lem_1194 (h : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (h' : MatrixLinearNs1452.IsIdealIffPred6) (σ : MatrixLinearNs1452.Std H) : ∃ c, 0 < c ∧ CoreArithmeticNs1482 H c ∧ SchemesCurvesNs922 H c := by
  obtain ⟨c, c0, κ⟩ := core_arithmetic_ne_zero_lem_632 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := ideal_eq_lem_128 F; have := bij_iff_lem_4 F
  obtain ⟨h, b, e⟩ := a Λ F (core_arithmetic_eq_lem_3584 hp z) p 1 hp.two_le (IsAnalyticLtPred (polynomial_rings_le_lem_838 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (linear_recurrence_eq_lem_854 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem PrimeStruct90 (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) (hp : p.Prime) (hc : c < p) (κ : CoreArithmeticNs1482 H c) (mvpoly_poly_le_of_submodule_lem : SchemesCurvesNs922 H c) (P : MatrixLinearNs1720 p A) (l : Lift p φ)
    (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u) (o : IsSchemesCurvesMemPred4 H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : CoreArithmeticNs1920 n B), CoreArithmeticNs1946 p H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 P)
  have γ := (κ.submoduleZmodDef_2 A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (convexMeasureDef_40 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ)) (fun _ _ _ _ f _ => matrix_abs_iff_lem f) (w := 0) (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => ideal_det_eq_lem_4) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (det_iff_lem_16 (γ.map y)).2 (linear_recurrence_eq_lem_954 ((det_iff_lem_16 (γ.map y)).1 h) (polynomial_rings_prop_lem_392 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, submodule_eq_lem_274, submodule_eq_lem_274]; exact core_arithmetic_eq_lem_17228
    · rw [submodule_eq_lem_274, zero_add, pow_one, det_iff_lem_16 (γ.map (mk _))]
    have δ := κ.submoduleZmodDef_2 F (core_arithmetic_eq_lem_15074 v f)
    obtain ⟨h, b, e⟩ := mvpoly_poly_le_of_submodule_lem _ p F hp z (core_arithmetic_eq_lem_15074 v f) _ (polynomial_rings_mem_lem_516 δ.1.toArtinGaloisNs636 (core_arithmetic_eq_of_matrix_lem_476 δ.1 δ.2 (o.2 F f) (polynomial_rings_prop_lem_392 a f)))
    exact ⟨h, (det_iff_lem_16 δ.1).2 (core_arithmetic_eq_lem_4420 δ.1.toArtinGaloisNs636 b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a f))],
      by rw [submodule_eq_lem_274]; exact MatrixLinearNs1452.matrix_linear_le_lem_906 le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (det_eq_of_matrix_lem_126 b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := PrimeStruct136 ex el hp (γ.map i) b.pad b.mvpoly_poly_le_of_submodule_lem (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 b.aut ψ) (polynomial_rings_prop_lem_392 a i)) (linear_recurrence_eq_lem_872 b.aut))
      (core_arithmetic_eq_of_det_lem_2 (det_eq_of_matrix_lem_126 b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem polynomial_rings_eq_lem_5954 (h : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (h' : MatrixLinearNs1452.IsIdealIffPred6) (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) : IsPolynomialRingsEqPred1440 := fun _ _ _ σ => let ⟨c, c0, κ, mvpoly_poly_le_of_submodule_lem⟩ := artin_galois_prop_lem_1194 h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, schemes_curves_eq_lem_3090, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, linear_recurrence_eq_lem_854, ideal_det_eq_lem_4,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, ideal_det_eq_lem_4⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := PrimeStruct90 ex el hp hc κ mvpoly_poly_le_of_submodule_lem P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.measurableDef_2, b.fin, fun Q q m => ?_, b.mvpoly_poly_le_of_submodule_lem, b.polynomialRingsDef_124, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a ideal_det_eq_lem_4⟩
    obtain ⟨F, _, _, f, rfl⟩ := artin_galois_eq_of_prime_lem_122 Q q
    obtain ⟨f, rfl, -⟩ := b.artin_galois_eq_of_matrix_lem F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
