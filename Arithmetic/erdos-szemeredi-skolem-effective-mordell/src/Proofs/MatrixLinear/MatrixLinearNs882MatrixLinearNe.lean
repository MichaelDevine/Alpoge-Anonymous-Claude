module
public import Proofs.ArtinGalois.PolynomialRingsNs1946CardAbsSum
public import Proofs.PolynomialRings.MatrixLinearNs882MvpolyPolyMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs542CoeffTotDeg
public import Proofs.PolynomialRings.PolynomialRingsNs2154Equations
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype PolynomialRingsNs1946

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem matrix_linear_ne_zero_lem_418 (M : ArtinGaloisNs80 s ρ w θ u v X n) :
    aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem matrix_linear_eq_zero_lem_542 (M : ArtinGaloisNs80 s ρ w θ u v X n) : M.value_2 ∘ M.base = forms M.ℓ ρ θ u (IsCardAbsSumLePred2 X w) := by
  funext j
  simp only [Function.comp_apply, ArtinGaloisNs80.value_2, M.val_fld_6554.1 j]
  exact mul_div_cancel_left₀ _ (matrix_linear_ne_zero_lem_418 M)

theorem matrix_linear_eq_zero_lem_372 (M : ArtinGaloisNs80 s ρ w θ u v X n) (i : ℕ) : aeval M.value_2 (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.value_2) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.value_2) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem matrix_linear_prop_lem_1532 (M : ArtinGaloisNs80 s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (ArtinGaloisNs1256.matrixLinearDef_1596 (M.value_2 ∘ M.base)) (M.value_2 k) := by
  rw [matrix_linear_eq_zero_lem_542]
  set t := forms M.ℓ ρ θ u (IsCardAbsSumLePred2 X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* ArtinGaloisNs1256.matrixLinearDef_1596 t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : ArtinGaloisNs1256.matrixLinearDef_1596 t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (ArtinGaloisNs1256.matrixLinearDef_1596 t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.mvpoly_poly_mem_fld k

end

theorem matrix_linear_prop_of_mvpoly_poly_lem_246 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

abbrev WittSubspaceNs16 (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def mvpolyPolyAbsDef {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : WittSubspaceNs16 N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => mvpolyPolyMvpolyDef rel p.1.1 fun i => (p.1.2 i : ℕ)

def IsIdealCardAbsExistsPred {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem ideal_card_exists_of_mvpoly_poly_lem_2 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef rel B e)}) ≤
    ArtinGaloisNs1256.mvpolyPolyIdealDef_16 ℚ (mvpolyPolyAbsDef (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : mvpolyPolyMvpolyDef rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem card_le_lem_212 (N s n : ℕ) : card (WittSubspaceNs16 N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_508 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, Bounded2 s (rel i)) (hΔ : Bounded2 s Δ)
    (j : WittSubspaceNs16 N s n) : Bounded2 (s * (3 * s)) (mvpolyPolyAbsDef rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact matrix_linear_prop_of_mvpoly_poly_lem_246 hs (hrel i)
  · exact matrix_linear_prop_of_mvpoly_poly_lem_246 hs ((combinatorics_graph_eq_lem_6106 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have h_step_hyp_1538 : ∀ i j : B, Bounded2 (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (combinatorics_graph_eq_lem_6106 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have diff_det_eq_of_matrix_lem_6 := (combinatorics_graph_eq_lem_6106 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => h_step_hyp_1538 i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine matrix_linear_prop_of_mvpoly_poly_lem_246 ?_ diff_det_eq_of_matrix_lem_6
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem matrix_linear_le_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.artin_galois_le_lem_3310 1 s
  have hs : s ≤ G^[1] s := hG.core_arithmetic_le_lem_262 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.artin_galois_le_of_nat_deg_lem hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.core_arithmetic_le_lem_770 h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.tensor_liouville_le_lem_8 h2 hp
  have h_le_hyp_13608 : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.log_le_lem_14 h_le_hyp_13608 hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.log_le_lem_14 h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.log_le_lem_14 hss' hs
  refine ⟨hG.up (hG.log_le_lem_14 (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.tensor_liouville_le_lem_8 (hG.up hs (by norm_num)) h3s

theorem matrix_linear_eq_lem_4228 (hE : IsMvpolyPolyEqPred78) (hS : IsMvpolyPolyIdealExistsPred24) : MatrixLinearNs882 := by
  intro artin_galois_exists_of_submodule_matrix_lem G hG core_arithmetic_eq_lem_14920 s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, h_step_hyp_15336, -, -, -, h_supp_mem_hyp_60, -, h_step_hyp_10906, h_sum_mem_hyp_86⟩ := M.size
  obtain ⟨r₀, hr₀, h_step_hyp_31200⟩ := hE artin_galois_exists_of_submodule_matrix_lem L M.N n M.value_2 M.base M.rel M.Δ
    (by rw [matrix_linear_eq_zero_lem_542]; exact M.indep) (matrix_linear_prop_lem_1532 M) M.closed M.relations hΔ
  have log_height_finrank_log_le_lem_8 := matrix_linear_le_lem_2 hG s
  have hcard : M.N + (n + 1) + card (WittSubspaceNs16 M.N s n) ≤ G^[6] s := by
    have hc := card_le_lem_212 M.N s n
    have deriv_coeff_nat_deg_le_lem_6 : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h_supp_mem_hyp_60) (Nat.pow_le_pow_right (by omega) h_supp_mem_hyp_60)
    have := log_height_finrank_log_le_lem_8.1
    omega
  have hbdd : ∀ j, Bounded2 (G^[6] s) (mvpolyPolyAbsDef (s := s) M.rel M.base M.Δ j) :=
    fun j => matrix_linear_prop_of_mvpoly_poly_lem_246 log_height_finrank_log_le_lem_8.2 (matrix_linear_prop_of_mvpoly_poly_lem_508 _ _ _ h_supp_mem_hyp_60 h_step_hyp_10906 h_step_hyp_15336 j)
  obtain ⟨res, h_step_hyp_22588, h_step_hyp_23794, h_step_hyp_42840⟩ := hS G hG core_arithmetic_eq_lem_14920.2.1 (G^[6] s) M.N (n + 1) (WittSubspaceNs16 M.N s n)
    (mvpolyPolyAbsDef (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, ideal_card_exists_of_mvpoly_poly_lem_2 M.rel M.base M.Δ h_sum_mem_hyp_86 h_step_hyp_31200⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_step_hyp_42840
  set h_eq_hyp_5828 := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * mvpolyPolyAbsDef (s := s) M.rel M.base M.Δ (.inr j) with h_step_hyp_58966
  have h0 : h_eq_hyp_5828 = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [h_step_hyp_58966, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := IsIdealCardAbsExistsPred h_eq_hyp_5828 M.rel, size := ?_, ne_zero := h_step_hyp_22588, polynomial_rings_le_lem_78 := ?_, smooth := ?_ }⟩
  · refine matrix_linear_prop_of_mvpoly_poly_lem_246 ?_ h_step_hyp_23794
    rw [← Function.iterate_add_apply]
    exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [IsIdealCardAbsExistsPred, h0, matrix_linear_eq_zero_lem_372]
    · exact matrix_linear_eq_zero_lem_372 M i
  · intro k _ z hz h_not_hyp_102 h_step_hyp_1370
    have h_step_hyp_21172 : aeval z h_eq_hyp_5828 = 0 := hz 0
    rw [h_step_hyp_58966, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at h_step_hyp_21172
    have h_step_hyp_55418 : aeval z (c (.inr (.inl default)) * mvpolyPolyAbsDef (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [mvpolyPolyAbsDef, aeval_rename]
      rw [h_not_hyp_102, mul_zero]
    rw [h_step_hyp_55418, sub_zero, sub_eq_zero, aeval_rename] at h_step_hyp_21172
    rw [h_step_hyp_21172] at h_step_hyp_1370
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using h_step_hyp_1370)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (IsIdealCardAbsExistsPred h_eq_hyp_5828 M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (mvpolyPolyMvpolyDef M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [mvpolyPolyMvpolyDef, AlgHom.map_det]; rfl
    rw [diff_det_eq_of_matrix_lem_6]; exact hm

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

public theorem matrix_linear_eq_lem_6944 : PolynomialRingsNs1946.MatrixLinearNs882 :=
  MatrixLinearNs882.matrix_linear_eq_lem_4228 MatrixLinearNs882.PolynomialRingsNs542.polynomial_rings_eq_lem_5406
    MatrixLinearNs882.PolynomialRingsNs2154.polynomial_rings_eq_lem_6382

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
