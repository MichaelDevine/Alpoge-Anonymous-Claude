module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly74
public import Proofs.MvPolynomial.MvpolyMatrixDet7
public import Proofs.MvPolynomial.MvpolyPolySubmoduleEq15
public import Proofs.MvPolynomial.MvpolyMatrixIdeal17
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype AuxNs5803

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem aeval_ne_zero_lem_17 (M : AuxNs400 s ρ w θ u v X n) :
    aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem aux_eq_lem_5531 (M : AuxNs400 s ρ w θ u v X n) : M.aux_sym_42 ∘ M.base = aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 X w) := by
  funext j
  simp only [Function.comp_apply, AuxNs400.aux_sym_42, M.aeval_eval_fld_4.1 j]
  exact mul_div_cancel_left₀ _ (aeval_ne_zero_lem_17 M)

theorem aeval_lem_14 (M : AuxNs400 s ρ w θ u v X n) (i : ℕ) : aeval M.aux_sym_42 (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.aux_sym_42) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.aux_sym_42) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem aux_lem_20805 (M : AuxNs400 s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (AuxNs2876.subalgebraDef_35 (M.aux_sym_42 ∘ M.base)) (M.aux_sym_42 k) := by
  rw [aux_eq_lem_5531]
  set t := aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* AuxNs2876.subalgebraDef_35 t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : AuxNs2876.subalgebraDef_35 t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (AuxNs2876.subalgebraDef_35 t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.aeval_eval_fld_3 k

end

theorem of_mvpoly_lem_184 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

abbrev AuxNs73 (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def aux_sym_104 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : AuxNs73 N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => aux_sym_14 rel p.1.1 fun i => (p.1.2 i : ℕ)

def aux_sym_4232 {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem ideal_finset_le_of_mvpoly_lem {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (aux_sym_14 rel B e)}) ≤
    AuxNs2876.mvpolyIdealDef_4 ℚ (aux_sym_104 (s := s) rel b Δ) := by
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
      have h0 : aux_sym_14 rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem card_le_lem_86 (N s n : ℕ) : card (AuxNs73 N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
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

theorem of_mvpoly_lem_433 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, aux_sym_388 s (rel i)) (hΔ : aux_sym_388 s Δ)
    (j : AuxNs73 N s n) : aux_sym_388 (s * (3 * s)) (aux_sym_104 rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact of_mvpoly_lem_184 hs (hrel i)
  · exact of_mvpoly_lem_184 hs ((aux_lem_31905 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have h_step_1308 : ∀ i j : B, aux_sym_388 (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (aux_lem_31905 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have aux_sym_6395 := (aux_lem_31905 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => h_step_1308 i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine of_mvpoly_lem_184 ?_ aux_sym_6395
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem aux_lem_23 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.aux_le_lem_9459 1 s
  have hs : s ≤ G^[1] s := hG.aux_sym_582 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.aux_sym_32 hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.aux_sym_1341 h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.aux_sym_351 h2 hp
  have h_step_49251 : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.aux_sym_266 h_step_49251 hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.aux_sym_266 h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.aux_sym_266 hss' hs
  refine ⟨hG.up (hG.aux_sym_266 (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.aux_sym_351 (hG.up hs (by norm_num)) h3s

theorem aux_lem_10002 (hE : mvpolyCoeffDef_10) (hS : mvpolyIdealCardDef_2) : AuxNs2236 := by
  intro aux_sym_2099 G hG aux_sym_6476 s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, h_step_13546, -, -, -, h_step_38299, -, h_step_9575, h_step_28110⟩ := M.size
  obtain ⟨r₀, hr₀, h_step_27533⟩ := hE aux_sym_2099 L M.N n M.aux_sym_42 M.base M.rel M.Δ
    (by rw [aux_eq_lem_5531]; exact M.indep) (aux_lem_20805 M) M.closed M.relations hΔ
  have aux_sym_2965 := aux_lem_23 hG s
  have hcard : M.N + (n + 1) + card (AuxNs73 M.N s n) ≤ G^[6] s := by
    have hc := card_le_lem_86 M.N s n
    have aux_sym_5406 : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h_step_38299) (Nat.pow_le_pow_right (by omega) h_step_38299)
    have := aux_sym_2965.1
    omega
  have hbdd : ∀ j, aux_sym_388 (G^[6] s) (aux_sym_104 (s := s) M.rel M.base M.Δ j) :=
    fun j => of_mvpoly_lem_184 aux_sym_2965.2 (of_mvpoly_lem_433 _ _ _ h_step_38299 h_step_9575 h_step_13546 j)
  obtain ⟨res, h_step_19977, h_step_21072, h_step_37830⟩ := hS G hG aux_sym_6476.2.1 (G^[6] s) M.N (n + 1) (AuxNs73 M.N s n)
    (aux_sym_104 (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, ideal_finset_le_of_mvpoly_lem M.rel M.base M.Δ h_step_28110 h_step_27533⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_step_37830
  set h_step_33542 := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * aux_sym_104 (s := s) M.rel M.base M.Δ (.inr j) with h_step_52190
  have h0 : h_step_33542 = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [h_step_52190, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := aux_sym_4232 h_step_33542 M.rel, size := ?_, ne_zero := h_step_19977, aux_sym_597 := ?_, smooth := ?_ }⟩
  · refine of_mvpoly_lem_184 ?_ h_step_21072
    rw [← Function.iterate_add_apply]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [aux_sym_4232, h0, aeval_lem_14]
    · exact aeval_lem_14 M i
  · intro k _ z hz h_step_22471 h_step_1167
    have h_step_18726 : aeval z h_step_33542 = 0 := hz 0
    rw [h_step_52190, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at h_step_18726
    have h_step_49070 : aeval z (c (.inr (.inl default)) * aux_sym_104 (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [aux_sym_104, aeval_rename]
      rw [h_step_22471, mul_zero]
    rw [h_step_49070, sub_zero, sub_eq_zero, aeval_rename] at h_step_18726
    rw [h_step_18726] at h_step_1167
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using h_step_1167)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have aux_sym_6395 : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (aux_sym_4232 h_step_33542 M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (aux_sym_14 M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [aux_sym_14, AlgHom.map_det]; rfl
    rw [aux_sym_6395]; exact hm

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

public theorem aux_lem_16254 : AuxNs5803.AuxNs2236 :=
  AuxNs2236.aux_lem_10002 AuxNs2236.MvpolyPolyNs19.aux_lem_24284
    AuxNs2236.MvpolyMatrixNs51.aux_lem_28503

end aux_sym_5167.aux_sym_6953.AuxNs6656
