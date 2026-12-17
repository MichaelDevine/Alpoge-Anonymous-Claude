module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyFinset10
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72
open Fintype (card)

namespace MvpolyPolyNs90

section AuxNs6858
variable {ν : Type}

theorem card_prod_of_mvpoly_lem {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, AuxNs302 d b (f i)) : AuxNs302 (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : aux_sym_388 0 (1 : MvPolynomial ν ℤ) := by
      simpa using AuxNs3435.mvpoly_lem_66 (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using of_mvpoly_lem_200 h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := of_mvpoly_lem_353 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact aux_lem_20031 h (by ring_nf; omega) (by ring_nf; omega)

theorem of_mvpoly_lem_461 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : AuxNs302 d b F) (k : ℕ) :
    AuxNs302 (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := card_prod_of_mvpoly_lem (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem mvpoly_sum_mem_of_finset_lem {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, AuxNs302 d b (M i)) :
    AuxNs302 d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show AuxNs3435.mvpolyCoeffSumDef_18 _ ≤ _
    refine (AuxNs3435.sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ i ∈ s, AuxNs3435.mvpolyCoeffSumDef_18 (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (AuxNs3435.le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', AuxNs3435.aux_lem_10125]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem mvpoly_lem_120 {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : AuxNs302 d b F) (f : ν → ν') :
    AuxNs302 d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact AuxNs3435.aux_sym_10023 (hF.2 k) f⟩

end AuxNs6858

section AuxNs1544
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem aux_iff_lem_851 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.AuxNs315 c t ϑ ↔ mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyEvalDef_14 c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [AuxNs1544.AuxNs315, AuxNs1544.aux_sym_271, guard, mvpolyPolyEvalDef_14, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem aux_ne_zero_lem_314 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : mvpolyPolyEvalDef_14 c t ϑ (guard 𝒮) ≠ 0) : mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, mvpolyPolyEvalDef_14, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def aux_decl_544 (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem mvpoly_aeval_lem_29 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0) :
    mvpolyPolyEvalDef_14 c t ϑ (aux_decl_544 𝒮 P g) = MvPolynomial.aeval (𝒮.aux_sym_271 c t ϑ) P * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [aux_decl_544, mvpolyPolyEvalDef_14, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have aux_sym_8921 : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at aux_sym_8921 ⊢
  simp only [mvpolyPolyEvalDef_14] at hB
  simp only [AuxNs1544.aux_sym_271, mvpolyPolyEvalDef_14, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB aux_sym_8921]
  simp [aux_sym_636]
  field_simp

def mvpolyDef_36 (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aux_eq_lem_15119 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    mvpolyPolyEvalDef_14 c t ϑ (mvpolyDef_36 𝒮 e j) = mvpolyPolyEvalDef_14 c t ϑ (𝒮.A (.inl (e j))) - t j * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B := by
  simp [mvpolyDef_36, mvpolyPolyEvalDef_14, aux_sym_636]

def mvpolyDef_21 (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem eq_of_mvpoly_lem_82 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (mvpolyDef_21 F) = mvpolyPolyEvalDef_14 c t ϑ F := by
  unfold mvpolyPolyEvalDef_14 mvpolyDef_21
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [aux_sym_636]
  · rcases i with i | i <;> simp [aux_sym_636]

end AuxNs1544

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem card_lem_132 {g : ℕ} (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l)) :
    AuxNs302 (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := of_mvpoly_lem_353 (of_mvpoly_lem_257 hW)
    (card_prod_of_mvpoly_lem Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => of_mvpoly_lem_353 (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem card_of_mvpoly_lem_5 {g : ℕ} (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : aux_sym_388 g P) :
    AuxNs302 ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (aux_decl_544 𝒮 P g) := by
  refine mvpoly_sum_mem_of_finset_lem _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (AuxNs3435.mvpoly_le_lem_232 P hα l).trans hP.1
  have aux_sym_8200 := card_prod_of_mvpoly_lem Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    aux_lem_20031 (of_mvpoly_lem_461 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have aux_sym_5406 := aux_lem_20031 (of_mvpoly_lem_461 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := of_mvpoly_lem_353 aux_sym_8200 aux_sym_5406
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aux_lem_8677 {g : ℕ} (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    AuxNs302 g (g + 3) (mvpolyDef_36 𝒮 e j) := by
  have hX : AuxNs302 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    of_mvpoly_lem_200 (AuxNs3435.mvpoly_lem_226 _)
  have h := of_mvpoly_lem_353 hX hB
  exact of_mvpoly_lem_55 (aux_lem_20031 (hA _) le_rfl (by omega)) (aux_lem_20031 h (by omega) (by omega))

theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have h_step_17156 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ h_step_17156
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ aux_sym_6031 a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end MvpolyPolyNs90

open MvpolyPolyNs90 in
theorem aux_sym_9181 : mvpolyPolyCardDef_5 := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : AuxNs302 g g 𝒮.W := hW
  have hB' : AuxNs302 g g 𝒮.B := hB
  have hA' : ∀ l, AuxNs302 g g (𝒮.A l) := hA
  set x := a + g + 2 with h_step_5469
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have h_step_32201 : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => mvpolyDef_21 (guard 𝒮),
    Sum.elim (fun i => mvpolyDef_21 (aux_decl_544 𝒮 (ρ i) g)) (fun j => mvpolyDef_21 (mvpolyDef_36 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine aux_lem_20031 (mvpoly_lem_120 (card_lem_132 𝒮 hW' hB' hA') _) (aux_le_lem_253 hG g ?_) (aux_le_lem_253 hG g ?_)
    · rw [← h_step_5469, h_step_32201]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← h_step_5469, h_step_32201]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine aux_lem_20031 (mvpoly_lem_120 (card_of_mvpoly_lem_5 𝒮 hB' hA' (hρ i)) _) (aux_le_lem_253 hG g ?_)
        (aux_le_lem_253 hG g ?_)
      · rw [← h_step_5469, h_step_32201]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← h_step_5469, h_step_32201]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine aux_lem_20031 (mvpoly_lem_120 (aux_lem_8677 𝒮 hB' hA' e j) _) (aux_le_lem_253 hG g ?_)
        (aux_le_lem_253 hG g ?_)
      · rw [← h_step_5469, h_step_32201]; nlinarith
      · rw [← h_step_5469, h_step_32201]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j h_step_30850 hD
      rw [eq_of_mvpoly_lem_82] at hD
      obtain ⟨h_step_22640, ht⟩ := h ((aux_iff_lem_851 𝒮 c t ϑ).2 ⟨h_step_30850, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [eq_of_mvpoly_lem_82, mvpoly_aeval_lem_29 𝒮 c t ϑ _ (hρ i).1 (aux_ne_zero_lem_314 𝒮 (.inr i) hD), h_step_22640 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [eq_of_mvpoly_lem_82, aux_eq_lem_15119]
        have hB0 := aux_ne_zero_lem_314 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [AuxNs1544.aux_sym_271] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨h_step_30850, hD⟩ := (aux_iff_lem_851 𝒮 c t ϑ).1 hreg
      have hD' : mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (mvpolyDef_21 (guard 𝒮)) ≠ 0 := by rwa [eq_of_mvpoly_lem_82]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := aux_ne_zero_lem_314 𝒮 (.inr i) hD
        have h2 := h (.inl i) h_step_30850 hD'
        simp only [Sum.elim_inl] at h2
        rw [eq_of_mvpoly_lem_82, mvpoly_aeval_lem_29 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := aux_ne_zero_lem_314 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) h_step_30850 hD'
        simp only [Sum.elim_inr] at h2
        rw [eq_of_mvpoly_lem_82, aux_eq_lem_15119, sub_eq_zero] at h2
        simp only [AuxNs1544.aux_sym_271]
        rw [div_eq_iff hB0, h2]
end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
