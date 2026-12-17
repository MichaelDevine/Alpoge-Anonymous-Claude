import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

private theorem aux_lem_12658 {𝒜 : Type} (Z : 𝒜 → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

private theorem aux_lem_12056 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [AuxNs75 σ] (α : σ) :
    aux_sym_7624 (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (AuxNs75.int α))
      (fun _ : Unit => K.aux_sym_6674 σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [aux_sym_198, aux_sym_190.aux_sym_6674, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem aux_lem_5619 (h_step_39162 : AuxNs2398) (h_step_21929 : nnrealDef_185) (h_step_21275 : AuxNs4971) {A : AuxStruct6}
    {n : ℕ} {K : aux_sym_190 A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ]
    (Z : σ × K.C → auxDef_263) (z : σ → ℝ) (h_step_36678 : AuxNs6477 Z (K.aux_decl_311 z) 0)
    (hsize : ∀ α, K.AuxNs32 (AuxNs75.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.AuxNs12 (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.aux_sym_5656 90 * K.lam * K.J)) y ∧
      K.S.AuxNs6603 (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.AuxNs4076 P Z (K.aux_sym_6674 σ) (Pi.single i t) y ((t : ℝ) * K.aux_sym_5656 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : AuxNs6477 (fun I => Z (α, I)) (fun I => z α + finsetCardDef K.x I) 0 :=
    aux_sym_5167.E.aux_sym_384.aux_sym_488 Z (K.aux_decl_311 z) 0 h_step_36678 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, aux_sym_9320, hD⟩, B, hB, hrep⟩ := hK.one (AuxNs75.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_step_8513, h_step_7348, h_step_27721, hdist⟩ := A.dist_le_of_nnreal_lem_53 hfin aux_sym_9320.aux_sym_7862 t
  refine ⟨y, ⟨h_step_8513, h_step_7348, h_step_27721.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP h_step_55255 => ?_⟩
  have hframe : AuxNs6901 P (K.aux_sym_6674 σ) := ((h_step_21275 K).1 σ).frame P
  have h1 : K.S.AuxNs4076 P Z (fun _ : Unit => K.aux_sym_6674 σ α) (Pi.single ((), j) 1) y₁ (K.aux_sym_5656 90)
      (100 * K.π) := by
    have := (h_step_21929 K.S P _ _ _ _ _ _ hP (hrep P hP h_step_55255)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (aux_lem_12658 _) (aux_lem_12056 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (h_step_21929 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (h_step_21929 K.S P _ _ _ _ _ _ hP h2).aux_sym_3679 y ((t : ℝ) * K.aux_sym_5656 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_step_39162 K.S P (K.aux_sym_6674 σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE


private theorem aux_le_lem_7309 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hN : K.AuxNs2514) {b : Bool} {z : ℝ}
    (h : K.AuxNs32 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_step_26212, h_step_23792, hW, aux_sym_4620, hx⟩ := hN.aux_sym_9445
  have aux_sym_5952 := hN.aux_lt_lem_956
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.aux_le_lem_17 aux_sym_5952.le (by norm_num)
  have h_step_14821 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self aux_sym_5952.le (hN.aux_le_lem_73 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.aux_sym_10236 := by simpa [aux_sym_190.AuxNs32] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.aux_sym_1296 + i * K.L := by
      simpa [aux_sym_190.AuxNs32] using h
    have hL := hN.aux_sym_9473
    have h_step_51390 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have h_step_52682 : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right h_step_51390 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.aux_eq_lem_1769, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left aux_sym_5952.le (hN.aux_lt_lem_883 12) (hN.aux_le_lem_42 (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_step_35099 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg aux_sym_5952.le (hN.aux_lt_lem_883 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem sum_eq_of_nnreal_lem_23 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.aux_decl_372 z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [aux_sym_190.aux_decl_372, AuxNs1028.aux_sym_127, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem aux_lem_26978 : auxDef_1647 := by
  intro h_step_49001 h_step_39162 h_step_21929 h_step_5812 h_step_21275 A n K hK σ _ _ _ Z z a h_step_36678 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    aux_lem_5619 h_step_39162 h_step_21929 h_step_21275 hK Z z h_step_36678 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with h_step_50861
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with h_step_40938
  have h_step_3798 : N ≤ K.Q ^ 16 := by
    rw [h_step_50861, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.aux_sym_9024
  have h_step_37720 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_step_3798
  have h_step_44265 : 1 ≤ K.ρ₁ := hN.aux_sym_5339.2.1
  have hk : 1 ≤ K.k := (hN.aux_le_lem_971 122).trans hN.nodes.1
  have h_step_36388 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_step_42370 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_step_3798
      _ = K.Q ^ 45 * K.ρ₁ := by rw [h_step_40938]; ring
      _ ≤ K.ρ₀ := hN.aux_sym_5339.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.aux_le_lem_971 28) h_step_44265
    have hQ := hN.fld_374
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [h_step_40938, this]
    nlinarith
  have aux_sym_5952 := hN.aux_lt_lem_956
  have hL := hN.aux_sym_9855
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.aux_sym_5656 90 * K.lam * K.J
    with h_step_47321
  have h_step_2497 : ∀ i, A.AuxNs12 R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_step_49687 : ∑ i, ((a i : ℝ) * c i + K.S.aux_sym_9945) =
      K.aux_decl_372 z a + (∑ i, (a i : ℝ)) * (K.aux_sym_5656 90 * K.lam * K.J) + N * K.S.aux_sym_9945 := by
    rw [sum_eq_of_nnreal_lem_23, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_step_47321, mul_add]
    rfl
  have aux_sym_6613 : (N : ℝ) * K.S.aux_sym_9945 ≤ K.J := by
    calc (N : ℝ) * K.S.aux_sym_9945 ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.aux_sym_9945 (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_step_37720.trans (hN.aux_le_lem_42 (by norm_num)))
            (div_nonneg aux_sym_5952.le (hN.aux_lt_lem_883 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.aux_lt_lem_883 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_step_30437 : (∑ i, (a i : ℝ)) * (K.aux_sym_5656 90 * K.lam * K.J) ≤ K.aux_sym_5656 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.aux_sym_5656 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.aux_sym_5656 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.aux_lt_lem_457 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.aux_sym_5656 90) * K.lam * K.J := by ring
      _ = K.aux_sym_5656 62 * K.lam * K.J := by rw [hN.aux_eq_lem_9808 (by norm_num : 90 = 62 + 28)]
  have h_step_34886 : 100 * K.aux_sym_5656 62 ≤ K.aux_sym_5656 60 := hN.aux_le_lem_760 (by norm_num)
  have h_step_40367 : (100 : ℝ) ≤ K.lam := by
    have := hN.aux_le_lem_2126 (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.aux_sym_6560
  have h_step_12285 : 1 ≤ K.aux_sym_5656 60 := hN.aux_le_lem_8983 le_rfl
  have h_step_52469 : 100 * K.J ≤ K.aux_sym_5656 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.aux_sym_5656 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this aux_sym_5952.le
  have h_step_4946 : ∑ i, ((a i : ℝ) * c i + K.S.aux_sym_9945) ≤ K.aux_decl_372 z a + K.aux_sym_5656 60 * K.lam * K.J := by
    have h1 : 100 * (K.aux_sym_5656 62 * K.lam * K.J) ≤ K.aux_sym_5656 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_step_34886 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_step_49687]
    linarith
  have h_step_12338 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.aux_le_lem_7795
    obtain ⟨h_step_18726, hz2⟩ := aux_le_lem_7309 hN (hsize i.1)
    have hκ := K.S.fld_2906
    exact mul_le_mul (mul_le_mul hj hN.aux_sym_10288.2 hκ hN.aux_lt_lem_1298.le) hz2 h_step_18726 (by positivity)
  have h_step_9743 : K.aux_decl_372 z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [sum_eq_of_nnreal_lem_23]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_step_12338 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.aux_lt_lem_1298; positivity)
  have h_step_41229 : K.aux_decl_372 z a + K.aux_sym_5656 60 * K.lam * K.J ≤ K.D₁ := by
    have h_step_16731 : K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_9100 (Nat.zero_le 60)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have h_step_47760 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.aux_le_lem_2126 (by norm_num)
    have h1 := hN.aux_le_lem_73 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.aux_sym_5656 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right h_step_16731 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.aux_sym_5339.2.2.1
    nlinarith
  have h_step_4932 : K.D₁ ≤ K.D₀ := by
    have h_step_46862 : 0 ≤ K.D₁ := le_trans (by positivity) hN.aux_sym_5339.2.2.1
    have h_step_53081 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_step_46862 h_step_53081).trans hN.nodes.2.2.1
  have h_step_48837 : ∑ i, ((a i : ℝ) * c i + K.S.aux_sym_9945) ≤ K.S.aux_sym_9049 := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.aux_le_lem_73 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.aux_le_lem_9556
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.aux_lt_lem_780.le h1
    linarith [hN.low.2.1]
  have h_step_51115 : N * R ≤ K.S.aux_sym_4644 :=
    (h_step_42370.trans h_step_36388).trans ((Nat.le_mul_of_pos_left _ (hN.aux_le_lem_971 200)).trans hN.low.1)
  have h_step_50292 : K.S.AuxNs6603 (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => AuxNs6901 P (K.aux_sym_6674 σ) ∧
      ∀ i, K.S.AuxNs4076 P Z (K.aux_sym_6674 σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.aux_sym_5656 90 + 2)
        (100 * K.π) := by
    have := (h_step_49001 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_step_49001 K.S).mono this le_rfl fun P _ hP =>
      ⟨((h_step_21275 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_step_43058, h_step_19039, hxD⟩, h_step_46901⟩ := h_step_5812 K.S Z (K.aux_sym_6674 σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.aux_sym_5656 90 + 2) (100 * K.π) _ h_step_2497 h_step_51115 h_step_48837 h_step_50292
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_step_46901
  have h_step_1806 : ∑ i, ((a i : ℝ) * K.aux_sym_5656 90 + 2 + K.S.aux_sym_79) ≤ K.aux_sym_5656 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.aux_sym_5656 90 + 2 + K.S.aux_sym_79) =
        (∑ i, (a i : ℝ)) * K.aux_sym_5656 90 + N * (2 + K.S.aux_sym_79) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← h_step_50861]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.aux_sym_5656 90 ≤ K.aux_sym_5656 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.aux_lt_lem_457 90).le).trans_eq
        (hN.aux_eq_lem_9808 (by norm_num : 90 = 62 + 28))
    have h_step_8417 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.fld_374]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_step_44265)).trans hN.aux_sym_5339.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_step_8417)
    have aux_sym_10106 := hN.aux_sym_5339.2.2.2
    have h_step_45204 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.aux_le_lem_42 (by norm_num)
    have aux_sym_6778 : 0 ≤ K.S.aux_sym_79 := Real.sqrt_nonneg _
    have aux_sym_4271 : (N : ℝ) * (2 + K.S.aux_sym_79) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_step_37720 (by linarith [hN.aux_le_lem_3550]) (by positivity) (hN.aux_lt_lem_883 16).le
    have := hN.aux_lt_lem_457 62
    linarith
  have h_step_15434 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.aux_sym_5341 ≤ K.μ := by
    have hμ := hN.aux_le_lem_9047
    have h_step_17229 := hN.aux_sym_5341.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_step_37720 (div_nonneg hμ (hN.aux_lt_lem_883 20).le)).trans_eq
        (hN.aux_lem_21413 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.aux_le_lem_17 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.aux_sym_5341 ≤ (K.Q : ℝ) ^ 16 * K.S.aux_sym_5341 := mul_le_mul_of_nonneg_right h_step_37720 h_step_17229
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.aux_le_lem_2126 (by norm_num)
    have h5 := hN.aux_sym_5341.2.1
    have aux_sym_10106 : 100 * ((K.Q : ℝ) ^ 16 * K.S.aux_sym_5341) ≤ (K.Q : ℝ) ^ 20 * K.S.aux_sym_5341 := by
      have := mul_le_mul_of_nonneg_right h4 h_step_17229
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_step_46901
  refine ⟨x, ⟨h_step_43058, h_step_19039.mono h_step_42370, hxD.trans (h_step_4946.trans h_step_41229)⟩,
    ⟨⟨h_step_43058, h_step_19039.mono (by rw [one_mul]; exact h_step_42370.trans h_step_36388), ?_⟩, B, ?_, fun P hP h_step_55255 => ?_⟩,
    hxD.trans h_step_4946⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_step_4946.trans h_step_41229)).trans h_step_4932
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_step_15434 (zero_le_one.trans A.aux_sym_10455))
  · obtain ⟨hfr, hd⟩ := hq P hP h_step_55255
    refine ⟨hfr, fun E hE => (hd E ?_).trans h_step_1806⟩
    simpa using hE

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
