import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.WittVector.WittMvpolyMatrixLe10
import Proofs.General.AuxLeLemmas155

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)
open aux_sym_5167.AuxNs1036.AuxNs3646

namespace AuxNs5897

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem mem_of_submodule_lem_92 (hL : wittPrimeDef_11) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * submoduleDef_114 p K (m + 1) w a) (hy' : y' ∈ submoduleDef_114 p K (m + 1) w b) :
    y * y' ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => aux_mem_lem_1003 hL w hc hd) hd

theorem aux_mem_lem_2644 (hL : wittPrimeDef_11) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, AuxNs1362 p K (m + 1) w c (a i k))
    (b : aux_sym_87 fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submoduleDef_114 p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : aux_sym_384 (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have aux_sym_8200 := AuxNs1417.sum_prod_mem_lem (submoduleDef_114 p K (m + 1) w) h1 hmul
    (fun v : aux_sym_384 (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have aux_sym_398 : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [aux_sym_398]
  refine hmono (le_of_eq ?_) aux_sym_8200
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem aux_lem_11979 {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : aux_sym_87 fun _ : κ × μ => m + 1) (I : aux_sym_87 fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, aux_sym_8248 p b (i, k) = aux_sym_8248 p I k) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : aux_sym_384 (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← AuxNs1417.sum_eq_lem_609, ← AuxNs1417.sum_eq_lem_609, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem mem_of_witt_matrix_lem_10 {Γ θ : ℕ} (hL : wittPrimeDef_11) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, AuxNs1362 p K (m + 1) w c (a i k))
    (b : aux_sym_87 fun _ : κ × μ => m + 1)
    (I : aux_sym_87 fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, aux_sym_8248 p b (i, k) = aux_sym_8248 p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submoduleDef_114 p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine aux_lem_8859 hL w ?_ (aux_mem_lem_2644 hL w a ha b)
  have hW := AuxNs1417.finsupp_le_lem_5 (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [aux_lem_11979 b I hcol]
  have hle : (Finsupp.weight (fun v : aux_sym_384 (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : aux_sym_384 (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem coeff_mem_of_witt_matrix_lem_8 (hL : wittPrimeDef_11) (lin : AuxNs6284) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, AuxNs1362 p K (m + 1) w c (ν l i)) (aux_sym_8976 : AuxNs1402 p m Γ θ x Q 𝔅)
    (I : aux_sym_87 fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (aux_sym_6637 p m x ν Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (aux_sym_8976 I' (by omega))
    (mem_of_witt_matrix_lem_10 hL hΓ w ν hν b I hcol hI))

theorem eq_of_submodule_lem_8 {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ h_step_32534 : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ h_step_32534) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ h_step_32534, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem aux_sym_9974 {ι : Type} [Fintype ι] (κ : AuxNs38 ι) {D W : ℕ} (h : κ.auxDef_3529 W) :
    κ.aux_sym_308 D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold AuxNs38.aux_sym_308
  exact (hk κ.kind).trans (by omega)

theorem aux_le_lem_5370 {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem aux_le_lem_10459 {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end AuxNs5897

open AuxNs5897 in
theorem aux_lem_5813 : AuxNs5897 := by
  intro hL lin aux_sym_3790 aux_sym_9805 h_step_15989 h_step_27643 hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk h_step_16022 hB
    hI h_step_45446 h_step_37741
  obtain ⟨-, -, -, h_step_38855, hσ, -⟩ := hC.aux_sym_9480
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, h_step_34073⟩ := hC.aux_sym_1605
  obtain ⟨-, -, h_step_17731⟩ := h_step_34073 f
  obtain ⟨-, aux_sym_6647, hfr, hβ⟩ := h_step_17731 j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨aux_sym_6589, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have h_step_24382 := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have h_step_46573 : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, AuxNs1362 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_step_26873 : ∀ i k, AuxNs1362 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact of_witt_lem_48 hL w (by exact_mod_cast Nat.add_le_add_left
                                        (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (of_witt_lem_25 hL w (hb (i, k)) (of_witt_lem_43 hL w hv' (P.σ j k)))
  have h_step_18722 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.aux_sym_900 z j = P.aux_sym_7565 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_7565, Matrix.mul_apply, ha]
    calc z.x l * P.aux_sym_288 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.aux_sym_288 z j l k) := by
          linear_combination (-(z.x l * P.aux_sym_288 z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.aux_sym_288 z j l k * h_step_18722 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, AuxNs1362 p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, AuxNs1362 p K (m + 1) w (g + (g + g) : ℕ) (P.aux_sym_7565 z j f l i) := fun l i => by
    unfold aux_sym_3711.aux_sym_7565
    rw [hinv]
    refine of_witt_lem_25 hL w (hxE l).1 (of_witt_lem_13 hL w ?_ ?_)
    · exact of_witt_lem_48 hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := of_witt_lem_25 hL w (of_witt_lem_25 hL w (witt_lem_47 (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.aux_sym_7565 z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b h_step_43635 => ?_
  obtain ⟨aux_sym_10077, h_step_36160, hidx⟩ := hM I' I b h_step_43635
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := mem_of_witt_matrix_lem_10 hL hΓ w a h_step_26873 b I h_step_36160 hI
  have h_step_27621 : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := aux_le_lem_10459 (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (aux_sym_6637 p m z.x (P.aux_sym_7565 z j f) Q).coeff I' ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (d : ℝ) →
      (aux_sym_6637 p m z.x (P.aux_sym_7565 z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * submoduleDef_114 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd h_step_41877
    refine Submodule.mem_sup_right ?_
    have h := mem_of_submodule_lem_92 hL w 𝔅 h_step_41877 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (aux_lem_8859 hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have h_step_18697 : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (coeff_mem_of_witt_matrix_lem_8 hL lin hΓ Q z.x (P.aux_sym_7565 z j f) w 𝔅 hch h_step_16022 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := aux_le_lem_5370 (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ aux_sym_8248 p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ submoduleDef_45 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        h_step_15989 p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.aux_sym_1567.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have h_step_27836 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.aux_sym_7090
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := aux_sym_3790 p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.aux_sym_7565 z j f) w 𝔅 I' i (by omega)
          (by have := hC.fld_477; omega) h_step_27836 hQ hC.aux_sym_3509 hch h_step_16022 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases h_step_3241 : ∑ i : Fin (s + r) with j.val ≤ i.val,
      aux_sym_8248 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk h_step_16022
        hB I' hI' h_step_3241)
  simp only [not_exists, not_le] at hUc
  have aux_sym_10642 : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (coeff_of_witt_lem_5 ⟨aux_sym_6589, v', hvv', hv'⟩).ne_zero
  have aux_sym_5848 : 2 * Finsupp.weight (fun q : aux_sym_384 (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have h_step_35581 := aux_sym_9805 p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b aux_sym_10642
        (fun q => by rw [ha]; linear_combination z.b j f q * h_step_18722 (P.σ j q.2))
    (fun q hq => aux_sym_6647 q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) aux_sym_5848
        (fun i => by rw [aux_sym_10077 i]; exact (hUc i).le)
    (fun k => by rw [h_step_36160 k]; exact h_step_45446 k) (by simp only [aux_sym_10077]; exact not_lt.1 h_step_3241)
        (by simp only [h_step_36160]; exact h_step_37741)
  have hcc := h_step_27643 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk h_step_16022 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).aux_sym_308 D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have aux_sym_8118 : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).aux_sym_308 D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).aux_sym_308 D W * p ^ m) = 1 := by
    rw [← mul_pow, coeff_eq_of_witt_lem_24 huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, coeff_eq_of_witt_lem_24 hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := eq_of_submodule_lem_8 aux_sym_8118 hV1 hXY hcc h_step_35581
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have h_step_1308 : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        AuxNs1362 p K (m + 1) (P.aux_sym_201 z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [aux_sym_3711.aux_sym_201] using aux_lem_32704 (K := K) (n := m + 1) hL (P.aux_sym_201 z (some j) f)
            (Sum.inr none)
      · simpa [aux_sym_3711.aux_sym_201] using aux_lem_32704 (K := K) (n := m + 1) hL (P.aux_sym_201 z (some j) f)
            (Sum.inr (some q))
    have h_step_10796 := le_of_witt_lem_2 hL (P.aux_sym_201 z (some j) f) _ h_step_1308 _ he₂
    refine aux_lem_8859 hL _ ?_ (aux_mem_lem_1003 hL _ he₁ h_step_10796)
    have h_step_2695 := (hσ j).1
    have h_step_53037 : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := aux_le_lem_5370 (a := g + k + 2) (by omega)
    have h_step_23066 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ submoduleDef_114 p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := aux_lem_4412 hL w hu0 ((P.shape f).aux_sym_308 D W * p ^ m)
    have h := mem_of_submodule_lem_92 hL w 𝔅 hb₁ (aux_mem_lem_1003 hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (aux_lem_8859 hL w ?_ hd')) h
    have h_step_52772 := aux_sym_9974 (P.shape f) (D := D) (h_step_38855 f)
    simp only [Fintype.card_sum, Fintype.card_fin] at h_step_52772
    have hpg : (P.shape f).aux_sym_308 D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul h_step_18697 h_step_18697
      have h1 : (P.shape f).aux_sym_308 D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).aux_sym_308 D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 h_step_18697
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).aux_sym_308 D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).aux_sym_308 D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have h_step_18467 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_step_173 : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).aux_sym_308 D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem of_witt_lem_48 (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem witt_lem_47 (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) (c : ℕ) (k : ℤ) :
    AuxNs1362 p K n w (c : ℝ) (k : WittVector p S) :=
  of_witt_lem_48 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem sum_mem_of_finset_lem_37 (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, AuxNs1362 p K n w (c : ℝ) (f i)) : AuxNs1362 p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_lem_47 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem prod_mem_of_witt_finset_lem (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, AuxNs1362 p K n w (c : ℝ) (f i)) :
    AuxNs1362 p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_lem_47 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem det_card_of_witt_lem_2 (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, AuxNs1362 p K n w (c : ℝ) (A a b)) :
    AuxNs1362 p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_finset_lem_37 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (witt_lem_47 h 0 (Equiv.Perm.sign σ : ℤ))
    (prod_mem_of_witt_finset_lem h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem matrix_card_of_witt_lem (h : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, AuxNs1362 p K n w (c : ℝ) (A a b))
    (i l : ι) :
    AuxNs1362 p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine det_card_of_witt_lem_2 h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using witt_lem_47 (K := K) (w := w) h c 1
    · simpa using witt_lem_47 (K := K) (w := w) h c 0
  · exact hA a b
end

theorem aux_lem_5402 : auxDef_4769 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, aux_sym_6395⟩ := hc.units
  obtain ⟨h_step_16731, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.aux_sym_288 z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_step_353⟩ := (aux_sym_6395 j).1
  choose x' hx' h_step_9973 using fun l => (hx l).2
  have hC : P.aux_sym_900 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [aux_sym_3711.aux_sym_900, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have h_step_46593 : ∀ a b, AuxNs1362 p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, aux_sym_3711.aux_sym_288]
    split_ifs
    · exact (h_step_16731 _).2 _
    · simpa using witt_lem_47 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using witt_lem_47 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := matrix_card_of_witt_lem (n := m + 1) h F g h_step_46593 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_step_353 hadj) (h_step_9973 l)
    refine of_witt_lem_48 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end aux_sym_5167.AuxNs1036

end
