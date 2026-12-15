import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.MatrixLinear.PolynomialRingsNs1402Iff160
import Proofs.ArtinGalois.BLinIndepExists
import Proofs.ArtinGalois.ArtinGaloisNs3178MatrixLinearEq
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsIff
import Proofs.PolynomialRings.PolynomialRingsNs2008MatrixLinearExists

set_option autoImplicit false
namespace ProjectiveVarieties.G
open MvPolynomial hiding funext
open ProjectiveVarieties.B.PolynomialRingsNs1402 MatrixLinearNs2160.MatrixLinearNs718.J ProjectiveVarieties.GeneralTypeCase
namespace MatrixLinearNs1474
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem norm_integral_eq_of_measurable_lem (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (polynomial_rings_eq_lem_6610.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {x : Fin N → R} (l : Fin N) {f : CombinatoricsGraphNs8 N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, ArtinGaloisNs3178.matrix_linear_eq_of_mvpoly_poly_lem_4 _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ Local2 K x O) :
    ∃ f g : CombinatoricsGraphNs8 N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, sumDef_200, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [matrix_linear_eq_of_mvpoly_poly_lem_4 l hf, matrix_linear_eq_of_mvpoly_poly_lem_4 l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := polynomial_rings_eq_lem_6610.2 ⟨div_ne_zero sumDef_200 x0, m l', by rw [inv_div]; exact m' l⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_4 l hg, ← div_mul_div_cancel₀ (pow_ne_zero k sumDef_200), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem matrix_linear_prop_of_val_lem_8 {c : ℕ} {J : Type} {G : J → CombinatoricsGraphNs8 N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (matrix_linear_mem_lem_1776 : z l = 1) (h_step_hyp_1026 : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (h_step_hyp_10892 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (mvpolyPolyMvpolyDef G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : CombinatoricsGraphNs8 N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (IsDerivExistsPred14 D u) ≤ V.valuation (IsDerivExistsPred14 D fun k => z (S k)) := bound D fun i => by
  have k := matrix_linear_mem_of_mvpoly_poly_lem_64 D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) h_step_hyp_10892 (fun i => G (ι i)) κ (fun i => h_step_hyp_1026 _) δ
    (M := Submodule.span V (Set.range fun k => val_iff_lem_160 D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, matrix_linear_mem_lem_1776, show val_iff_lem_160 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : CombinatoricsGraphNs8 N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) h_step_hyp_10892
  rw [e]
  exact mvpoly_poly_ne_zero_lem_320 D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (polynomial_rings_eq_lem_6610.1 b).2.2 (k f) (k g)
theorem tac_step_4 {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.Regular2 D m g) : UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end MatrixLinearNs1474
open MatrixLinearNs1474 in
theorem matrix_linear_eq_lem_636 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 := by
  intro o matrix_linear_eq_lem_6526 N n K R _ _ _ _ x y D O ⟨d, I, matrix_linear_le_lem_2338, cut, artin_galois_prop_of_ideal_lem_22⟩ polynomial_rings_iff_lem_218 hO
  have m₀ : IsModel n d 0 0 I := ⟨cut, matrix_linear_le_lem_2338.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (matrix_linear_le_lem_2338.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.ArtinGaloisNs812.lin_indep_exists_lem I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨h_step_hyp_15034, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.ArtinGaloisNs812.prime_eq_lem_14 o.toCoreArithmeticStruct100.toPolynomialRingsStruct298.toCoreArithmeticNs14.toCoreArithmeticStruct302.toCoreArithmeticStruct364 o.schemes_curves_ne_zero_lem_170 m₀ g1 fun f p => B.ArtinGaloisNs812.artin_galois_le_of_submodule_sum_lem ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).2 matrix_linear_le_lem_2338).2.2 inferInstance
  have polynomial_rings_exists_lem_116 : x ≠ 0 := fun z => (ProjectiveVarieties.W.PolynomialRingsNs2008.prod_eq_lem_460 o.sat m₀).2.2 ⟨0, by omega⟩
    ((artin_galois_prop_of_ideal_lem_22.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, matrix_linear_mem_lem_1936⟩, h4⟩ := matrix_linear_eq_lem_6526 N K R x O polynomial_rings_exists_lem_116 hO
  have zmodZmodDef_114 := (h4 l x0).1 matrix_linear_mem_lem_1936
  have coreArithmeticDef_2210 : ∀ a, a ∈ Local2 K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have convexMeasureDef_464 : ∀ j, aeval x (G j) = 0 := fun j => (artin_galois_prop_of_ideal_lem_22.1 _ _ (hd j)).1 (g1 j).1
  have matrix_linear_mem_lem_1776 : (fun j => x j / x l) l = 1 := div_self x0
  have h_step_hyp_1026 : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [matrix_linear_eq_of_mvpoly_poly_lem_4 l (hd j), convexMeasureDef_464, zero_div]
  obtain ⟨S, ι, κ, artinGaloisDef_1218, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (mvpolyPolyMvpolyDef G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := artin_galois_eq_lem_6632 (algebraMap K R) hO matrix_linear_mem_lem_1936
    obtain ⟨S, ι, κ, -, u, r⟩ := o.val_fld_5140 N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans matrix_linear_mem_lem_1776)) fun j => Subtype.ext ((e _).trans (h_step_hyp_1026 j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ArtinGaloisNs3178.mvpoly_poly_exists_lem_126 (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have artin_galois_le_lem_508 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.val_fld_1066 N _ d K R _ G x l hd sc'
    ⟨polynomial_rings_exists_lem_116, fun f k h => (SetLike.ext_iff.1 h_step_hyp_15034 f).trans (artin_galois_prop_of_ideal_lem_22.1 f k h)⟩ x0
  have matrix_linear_le_lem_1332 := o.val_fld_5812 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have polynomial_rings_le_lem_1280 : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : CombinatoricsGraphNs8 N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 zmodZmodDef_114)
  have matrixLinearDef_216 : ∀ a : R, (∀ O' : ValuationSubring R, Local2 K x O ⊆ O' → a ∈ O') → a ∈ Local2 K x O := fun a h => by
    obtain ⟨a, matrix_eq_lem_2602, s, ms, u, rfl⟩ := MatrixLinearNs1474.norm_integral_eq_of_measurable_lem (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 matrix_linear_mem_lem_1936 m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((polynomial_rings_le_lem_1280 _).2 ⟨f, rfl⟩)).1 ((hW _ ((polynomial_rings_le_lem_1280 _).2 ⟨g, rfl⟩)).2 u)
    exact (coreArithmeticDef_2210 _).2 (mul_mem (AB matrix_eq_lem_2602) ((dom s (AB ms)).2 u))
  have δ0 := (polynomial_rings_eq_lem_6610.1 artinGaloisDef_1218).1
  have IsCoreArithmeticExistsPred468 : (IsDerivExistsPred14 D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := matrix_linear_prop_of_val_lem_8 D matrix_linear_mem_lem_1776 h_step_hyp_1026 r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (polynomial_rings_eq_lem_6610.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, matrix_linear_eq_lem_4104, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, coreArithmeticDef_570⟩ := (polynomial_rings_le_lem_1280 _).1 a.2
        obtain ⟨g, eg⟩ := (polynomial_rings_le_lem_1280 _).1 b.2
        refine ⟨f, g, polynomial_rings_eq_lem_6610.2 ⟨fun z => nonZeroDivisors.ne_zero matrix_linear_eq_lem_4104 (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [coreArithmeticDef_570, eg]
        exact e.symm
    have mvpolyPolyDef_950 : IsDerivExistsPred14 D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (polynomial_rings_iff_lem_218.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, mvpolyPolyDef_950, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (coreArithmeticDef_2210 _).2 (zmodZmodDef_114 _), IsCoreArithmeticExistsPred468, fun u hu => matrix_linear_prop_of_val_lem_8 D matrix_linear_mem_lem_1776 h_step_hyp_1026 r O hO matrix_linear_mem_lem_1936 artinGaloisDef_1218 u fun i => rep x0 matrix_linear_mem_lem_1936 (hu i)⟩,
    fun M g polynomial_rings_eq_lem_3886 => matrixLinearDef_216 _ fun W hW => (val_iff_lem_76 IsCoreArithmeticExistsPred468 M).1 ?_⟩, matrixLinearDef_216⟩
  have IsExpNormExistsPred16 : ∀ a ∈ B, a ∈ W := fun a m => hW ((coreArithmeticDef_2210 a).2 m)
  have h_eq_hyp_2080 := AB ((polynomial_rings_le_lem_1280 _).2 ⟨mvpolyPolyMvpolyDef G ι κ, rfl⟩)
  have h_eq_hyp_4052 : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (mvpolyPolyMvpolyDef G ι κ)) = 1 := polynomial_rings_eq_lem_6610.2 ⟨δ0, IsExpNormExistsPred16 _ h_eq_hyp_2080, IsExpNormExistsPred16 _ ((dom _ h_eq_hyp_2080).2 artinGaloisDef_1218)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at h_eq_hyp_4052
  have h_step_hyp_38630 : UniformBounds.ArtinGaloisNs1316 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ PolynomialRingsNs1892.expDef_4 n) := by
    have := PolynomialRingsNs1892.polynomial_rings_iff_lem_218 (PolynomialRingsNs1892.expDef_4 n) polynomial_rings_iff_lem_218
    rwa [show y ∘ PolynomialRingsNs1892.expDef_4 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.val_fld_6150 N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨polynomial_rings_exists_lem_116, convexMeasureDef_464⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_hyp_38630 (PolynomialRingsNs1892.tac_step_4 (PolynomialRingsNs1892.expDef_4 n) (MatrixLinearNs1474.tac_step_4 polynomial_rings_eq_lem_3886)) W
    (fun a => IsExpNormExistsPred16 _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => IsExpNormExistsPred16 _ (zmodZmodDef_114 j), h_eq_hyp_4052⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end ProjectiveVarieties.G
