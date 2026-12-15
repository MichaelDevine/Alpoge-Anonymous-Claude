import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical

namespace MatrixLinearNs2560
variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K)

theorem sum_exists_lem {D : Type} [AddCommGroup D] [Module K D] {n : ℕ} (b₀ : Basis (Fin n) K D) (S : Set D)
    (hS : S.Finite) (sp : Submodule.span K S = ⊤) :
    ∃ b : Basis (Fin n) K D, (∀ i, b i ∈ S) ∧ ∀ v ∈ S, ∀ i, b.repr v i ∈ W := by
  have := hS.to_subtype
  let c := Basis.ofSpan sp.ge
  let c' := c.reindex (c.indexEquiv b₀)
  have hc : ∀ i, c' i ∈ S := fun i => Basis.ofSpan_subset sp.ge ⟨_, (c.reindex_apply _ i).symm⟩
  have : Nonempty (Fin n → S) := ⟨fun i => ⟨_, hc i⟩⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finite.exists_max fun v : Fin n → S => W.valuation (b₀.det fun i => v i)
  have h0 : b₀.det (fun i => (v i : D)) ≠ 0 := fun z => by
    have := core_arithmetic_eq_lem_15176 fun i => ⟨_, hc i⟩
    rw [z, map_zero, le_zero_iff, map_eq_zero] at this
    exact (b₀.isUnit_det c').ne_zero this
  obtain ⟨li, submoduleDef_184⟩ := (b₀.is_basis_iff_det).2 h0.isUnit
  refine ⟨Basis.mk li submoduleDef_184.ge, fun i => by simp, fun w hw i => ?_⟩
  have e := LinearMap.congr_fun (b₀.det_smul_mk_coord_eq_det_update li submoduleDef_184.ge i) w
  have u : Function.update (fun i => (v i : D)) i w = fun j => (Function.update v i ⟨w, hw⟩ j : D) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have e' : b₀.det (fun i => (v i : D)) * (Basis.mk li submoduleDef_184.ge).repr w i =
      b₀.det fun j => (Function.update v i ⟨w, hw⟩ j : D) := by rw [← u]; exact e
  have := core_arithmetic_eq_lem_15176 (Function.update v i ⟨w, hw⟩)
  rw [← e', map_mul] at this
  rw [← W.valuation_le_one_iff]
  exact (mul_le_iff_le_one_right (zero_lt_iff.2 ((_root_.map_ne_zero _).2 h0))).1 this

theorem polynomial_rings_eq_lem_2502 {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] (S : Set (E →ₗ[K] K))
    (hS : S.Finite) (sep : ∀ x, x ≠ 0 → ∃ l ∈ S, l x ≠ 0) :
    ∃ e : Basis (Fin (finrank K E)) K E, ∀ x, (∀ i, e.repr x i ∈ W) ↔ ∀ l ∈ S, l x ∈ W := by
  obtain ⟨b, hb, hW⟩ := sum_exists_lem W (finBasis K E).dualBasis S hS (Submodule.span_eq_top_of_ne_zero sep)
  refine ⟨b.dualBasis.map (evalEquiv K E).symm, fun x => ?_⟩
  have r : ∀ i, (b.dualBasis.map (evalEquiv K E).symm).repr x i = b i x := fun i => by simp
  simp only [r]
  refine ⟨fun h l hl => ?_, fun h i => h _ (hb i)⟩
  rw [← b.sum_repr l, LinearMap.sum_apply]
  exact sum_mem fun i _ => mul_mem (hW l hl i) (h i)

variable {W} {f : L}

theorem core_arithmetic_mem_lem_34 (U : ValuationSubring L) {x y : L} (h : U.valuation x = U.valuation y) : x / y ∈ U := by
  rw [← U.valuation_le_one_iff, map_div₀, h]
  exact div_self_le_one _

theorem artin_galois_ne_zero_lem (hf : Transcendental K f) (ne : (tot_deg_sum_prod_exists_lem W f).Nonempty)
    (core_arithmetic_eq_lem_15176 : ∀ (V : Comp2 L W) x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a))
    (hG : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∀ p : K[X], aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) {p : K[X]} (p0 : p ≠ 0) :
    ∃ a : K, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (aeval f (C a * p)) = 1 := by
  obtain ⟨V₀, h₀⟩ := ne
  have linear_recurrence_eq_lem_96 : aeval f p ≠ 0 := fun z => hf ⟨p, p0, z⟩
  have ev : ∀ a : K, aeval f (C a⁻¹ * p) = aeval f p / algebraMap K L a := fun a => by
    rw [map_mul, aeval_C, map_inv₀, mul_comm, div_eq_mul_inv]
  have tr : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∀ V' ∈ tot_deg_sum_prod_exists_lem W f, ∀ a : K, aeval f p / algebraMap K L a ∈ V.V →
      aeval f p / algebraMap K L a ∈ V'.V := fun V h V' h' a m => by
    rw [← ev] at m ⊢
    exact (hG _ h' _).2 ((hG _ h _).1 m)
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_15176 V₀ (aeval f p)
  have a0 : algebraMap K L a ≠ 0 := fun z => linear_recurrence_eq_lem_96 (by simpa [z] using ha)
  refine ⟨a⁻¹, fun V h => ?_⟩
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 V (aeval f p)
  have c0 : algebraMap K L c ≠ 0 := fun z => linear_recurrence_eq_lem_96 (by simpa [z] using hc)
  have m1 := tr _ h₀ _ h a (core_arithmetic_mem_lem_34 _ ha)
  have log_sum_prod_exists_lem := mul_mem (core_arithmetic_mem_lem_34 _ ha.symm) (tr _ h _ h₀ c (core_arithmetic_mem_lem_34 _ hc))
  rw [div_mul_div_cancel₀ linear_recurrence_eq_lem_96, ← map_div₀, V₀.above, ← V.above, map_div₀] at log_sum_prod_exists_lem
  have abelian_heights_eq_lem_2914 := mul_mem log_sum_prod_exists_lem (core_arithmetic_mem_lem_34 _ hc.symm)
  rw [div_mul_div_cancel₀ c0, ← inv_div, ← V.V.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero linear_recurrence_eq_lem_96 a0)))] at abelian_heights_eq_lem_2914
  rw [ev]
  exact le_antisymm ((V.V.valuation_le_one_iff _).2 m1) abelian_heights_eq_lem_2914

theorem mvpoly_poly_exists_lem_294 {ι : Type} [Fintype ι] (y : ι → K⟮f⟯) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ i, ∃ q : K[X], aeval f q = aeval f p * y i := by
  have : ∀ i, ∃ p : K[X], p ≠ 0 ∧ ∃ q : K[X], aeval f q = aeval f p * y i := fun i => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff K (y i : L)).1 (y i).2
    by_cases z : aeval f s = 0
    · exact ⟨1, one_ne_zero, 0, by simp [e, z]⟩
    · exact ⟨s, fun h => z (by simp [h]), r, by rw [e, mul_div_cancel₀ _ z]⟩
  choose p p0 q hq using this
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i => ⟨(∏ j ∈ Finset.univ.erase i, p j) * q i, ?_⟩⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, hq, mul_assoc]

theorem mvpoly_poly_exists_lem_122 (hf : Transcendental K f) (ne : (tot_deg_sum_prod_exists_lem W f).Nonempty)
    (core_arithmetic_eq_lem_15176 : ∀ (V : Comp2 L W) x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a))
    (hG : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∀ p : K[X], aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (E : Submodule K L) [FiniteDimensional K E] : ∃ S : Set (E →ₗ[K] K), S.Finite ∧ (∀ x, x ≠ 0 → ∃ l ∈ S, l x ≠ 0) ∧
      ∀ x : E, (∀ l ∈ S, l x ∈ W) ↔ ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V := by
  let b := finBasis K E
  obtain ⟨p, p0, hq⟩ := mvpoly_poly_exists_lem_294 fun i : _ × _ => β.repr (b i.1) i.2
  obtain ⟨c, hc⟩ := artin_galois_ne_zero_lem hf ne core_arithmetic_eq_lem_15176 hG p0
  choose q hq using hq
  let Q : Fin d → E →ₗ[K] K[X] := fun a => b.constr K fun j => C c * q (j, a)
  have hQ : ∀ a x, aeval f (Q a x) = aeval f (C c * p) * (β.repr x a : L) := fun a x => by
    have : (aeval f).toLinearMap ∘ₗ Q a = LinearMap.mulLeft K (aeval f (C c * p)) ∘ₗ K⟮f⟯.val.toLinearMap ∘ₗ
        (β.coord a).restrictScalars K ∘ₗ E.subtype := b.ext fun j => by simp [Q, hq]
    exact LinearMap.congr_fun this x
  obtain ⟨V₀, h₀⟩ := ne
  refine ⟨Set.range fun i : Fin d × ℕ => lcoeff K i.2 ∘ₗ Q i.1, ?_, fun x x0 => ?_, fun x => ?_⟩
  · let T : Finset ℕ := Finset.univ.biUnion fun i => (q i).support
    refine ((((Finset.univ ×ˢ T : Finset (Fin d × ℕ)).finite_toSet).image
      fun i => lcoeff K i.2 ∘ₗ Q i.1).insert 0).subset ?_
    rintro _ ⟨⟨a, n⟩, rfl⟩
    by_cases h : n ∈ T
    · exact .inr ⟨(a, n), by simpa using h, rfl⟩
    · refine .inl (b.ext fun j => ?_)
      have : (q (j, a)).coeff n = 0 := by
        by_contra z
        exact h (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, mem_support_iff.2 z⟩)
      simp [Q, this]
  · by_contra h
    refine x0 (Subtype.ext (β.repr.injective (Finsupp.ext fun a => Subtype.ext ?_)))
    have z : Q a x = 0 := Polynomial.ext fun n => by
      by_contra z
      exact h ⟨_, ⟨(a, n), rfl⟩, by simpa using z⟩
    have e := hQ a x
    have n0 : aeval f (C c * p) ≠ 0 := fun z => by simpa [z] using hc _ h₀
    rw [z, map_zero] at e
    simpa using (mul_eq_zero.1 e.symm).resolve_left n0
  · have k : ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V ↔ ∀ n, (Q a x).coeff n ∈ W := fun a V h => by
      rw [← hG _ h, hQ, ← V.V.valuation_le_one_iff, ← V.V.valuation_le_one_iff, V.V.valuation.map_mul, hc _ h, one_mul]
    refine ⟨fun h a V hV => (k a V hV).2 fun n => h _ ⟨(a, n), rfl⟩, ?_⟩
    rintro h _ ⟨⟨a, n⟩, rfl⟩
    exact (k a _ h₀).1 (h a _ h₀) n

theorem sum_eq_lem_1344 (V : Comp2 L W) {n : ℕ} {e : Fin n → L} (he : ∀ i, e i ∈ V.V) (c : Fin n → W) :
    V.zmodZmodDef (∑ i, (c i : K) • e i) = ∑ i, residue W (c i) • V.zmodZmodDef (e i) := by
  have : ∑ i, (c i : K) • e i = ((∑ i, V.IsTensorLiouvilleEqPred10 (c i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [this, V.core_arithmetic_eq_zero_lem_1006, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, V.core_arithmetic_eq_zero_lem_240 (he i), Algebra.smul_def]
  rfl

theorem mvpoly_poly_val_le_lem {A : Set (Comp2 L W)} (fin : A.Finite) (ne : A.Nonempty)
    (core_arithmetic_eq_lem_15176 : ∀ (V : Comp2 L W) x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {n : ℕ} {e : Fin n → L}
    (li : LinearIndependent K e) (h : ∀ c : Fin n → K, (∀ i, c i ∈ W) ↔ ∀ V ∈ A, ∑ i, c i • e i ∈ V.V) :
    LinearIndependent (ResidueField W) fun i (V : A) => V.1.zmodZmodDef (e i) := by
  have he : ∀ V ∈ A, ∀ i, e i ∈ V.V := fun V hV i => by
    have := (h (Pi.single i 1)).1 (fun j => by
      rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) V hV
    simpa [Pi.single_apply] using this
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  choose c hc using fun j => residue_surjective (g j)
  set x := ∑ j, (c j : K) • e j with hx
  rw [← hc i]
  by_cases x0 : x = 0
  · rw [show c i = 0 from Subtype.ext (Fintype.linearIndependent_iff.1 li _ x0 i), map_zero]
  choose a ha using fun V => core_arithmetic_eq_lem_15176 V x
  have a0 : ∀ V, algebraMap K L (a V) ≠ 0 := fun V z => x0 (by simpa [z] using ha V)
  obtain ⟨V₀, h₀, IsMatrixLinearLePred76⟩ := Set.exists_max_image A (fun V => W.valuation (a V)) fin ne
  have matrix_linear_eq_lem_4104 : a V₀ ≠ 0 := (_root_.map_ne_zero _).1 (a0 V₀)
  have lt : V₀.V.valuation x < 1 := by
    rw [← V₀.coeff_iff_lem_18 ((h _).1 (fun j => (c j).2) _ h₀), sum_eq_lem_1344 V₀ (he _ h₀)]
    simpa [hc] using congrFun hg ⟨V₀, h₀⟩
  have m : (c i : K) / a V₀ ∈ W := by
    refine (h fun j => c j / a V₀).2 (fun V hV => ?_) i
    have m1 : a V / a V₀ ∈ W := by
      rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (IsMatrixLinearLePred76 V hV) zero_le'
    have log_sum_prod_exists_lem := mul_mem (core_arithmetic_mem_lem_34 _ (ha V)) ((V.above _).2 m1)
    rw [map_div₀, div_mul_div_cancel₀ (a0 V), hx, Finset.sum_div] at log_sum_prod_exists_lem
    convert log_sum_prod_exists_lem using 2 with j
    rw [Algebra.smul_def, Algebra.smul_def, map_div₀, div_mul_eq_mul_div]
  apply (algebraMap (ResidueField W) V₀.PolynomialRingsStruct14).injective
  rw [map_zero, ← V₀.val_iff_lem_208, V₀.coeff_iff_lem_18 ((V₀.above _).2 (c i).2), ← div_mul_cancel₀ (c i : K) matrix_linear_eq_lem_4104, map_mul,
    map_mul, ← ha]
  exact (mul_le_of_le_one_left' ((V₀.V.valuation_le_one_iff _).2 ((V₀.above _).2 m))).trans_lt lt

end MatrixLinearNs2560
open MatrixLinearNs2560

theorem matrix_linear_eq_lem_3896 (h : CoreArithmeticStruct112) : CombinatoricsGraphNs40 := by
  intro K L _ _ _ _ _ _ W hW f hf E _
  have hB := (h.basic K L W hW).2.2.1
  obtain ⟨fin, ne, -, -, polynomial_rings_eq_lem_148, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, β, -, -, hβ, -, -, hr⟩ := h.frame K L W hW f hf
  have core_arithmetic_eq_lem_15176 := fun V => (hB V).2.1
  obtain ⟨S, hS, sep, hx⟩ := mvpoly_poly_exists_lem_122 hf ne core_arithmetic_eq_lem_15176 (fun V hV => ((hB V).2.2.2 f hV).2) β E
  obtain ⟨e, he⟩ := polynomial_rings_eq_lem_2502 W S hS sep
  have ball : ∀ x : E, (∀ i, e.repr x i ∈ W) ↔ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (x : L) ∈ V.V := fun x => by
    rw [he, hx]
    refine ⟨fun m V hV => ?_, hr x⟩
    rw [← β.sum_repr x]
    exact sum_mem fun a _ => mul_mem (m a V hV) (((polynomial_rings_eq_lem_148 _).1 (hβ a)).2 V hV)
  have li : LinearIndependent K fun i => (e i : L) := e.linearIndependent.map' E.subtype E.ker_subtype
  have h_step_hyp_57608 : ∀ c : _ → K, (∀ i, c i ∈ W) ↔ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∑ i, c i • (e i : L) ∈ V.V := fun c => by
    have := ball (∑ i, c i • e i)
    rw [e.repr_sum_self] at this
    simpa using this
  refine ⟨fun i => e i, li, ?_, mvpoly_poly_val_le_lem fin ne core_arithmetic_eq_lem_15176 li h_step_hyp_57608, fun x => ⟨?_, fun ⟨m, m'⟩ => ?_⟩⟩
  · have := congrArg (Submodule.map E.subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  · rintro ⟨c, hc, rfl⟩
    exact ⟨sum_mem fun i _ => E.smul_mem _ (e i).2, (h_step_hyp_57608 c).1 hc⟩
  · refine ⟨e.repr ⟨x, m⟩, (ball _).2 m', ?_⟩
    refine (congrArg E.subtype (e.sum_repr ⟨x, m⟩)).symm.trans ?_
    rw [map_sum]
    rfl

end Arithmetic2.CoreArithmeticNs50
