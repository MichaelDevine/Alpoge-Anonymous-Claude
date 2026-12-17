module
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureMatrixAlgHom2
public import Proofs.Measure.MeasureGaloisNumberFieldLe378
public import Proofs.Measure.MeasureGaloisNumberFieldEq140
public import Proofs.Measure.MeasureGaloisNumberFieldIff6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)
variable {H' k : ℕ} {G : Subgroup auxDef_4947} [Fintype G]

def auxDef_1250 (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def auxDef_10559 (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.auxDef_1250 hk i), 1)

theorem number_field_le_lem_16 {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have aux_sym_3753 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have aux_sym_6647 : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [aux_sym_3753, aux_sym_6647, hneg] <;> push_cast <;> linarith

end AuxNs1686

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup auxDef_4947} [Fintype G]

open Classical in
def algHomDef_110 (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.aux_sym_118 (w.auxDef_10354 β (x i).1)) then x else w.auxDef_10559 hk

theorem injective_of_alg_hom_card_lem (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.aux_sym_118 (w.auxDef_10354 β (T.algHomDef_110 β hk x i).1)) := by
  unfold algHomDef_110
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.aux_decl_33 β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.aux_decl_33 β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.fld_1166.ne'
    simp only [auxDef_10559, auxDef_1250, auxDef_10354, algHomSumDef_3, AuxNs6106.aux_sym_118, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem of_alg_hom_lem_167 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.aux_sym_2277 β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.of_alg_hom_lem_119 β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.of_alg_hom_lem_119 β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [AuxNs6106.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [AuxNs6106.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold AuxNs6106.aux_sym_2277 AuxNs6106.aux_sym_3093
  rw [e0, e2]

theorem log_sqrt_le_of_alg_hom_lem_3 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    aux_sym_2804 (w.W.F (aux_sym_1917.F (Setoid.ker (T.aux_sym_2277 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact aux_sym_9833.Field.AuxNs305.MeasureGaloisNs16.log_sqrt_le_of_alg_hom_lem T β hY hN l

theorem log_sqrt_le_of_nnreal_lem {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : auxDef_4947) :
    aux_sym_2804 (w.W.F (((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact aux_sym_9833.Field.AuxNs305.MeasureGaloisNs16.log_sqrt_le_of_nnreal_lem_3 w hY hN hθ hθ₁ g

theorem of_nnreal_lem_85 {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : auxDef_4947) :
    (((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).move g.1).AuxNs392 := by
  exact aux_sym_9833.AuxNs5018.of_nnreal_lem_264 Y (w.aux_sym_1597 Y N') hθ g

def numberFieldMatrixAlgHomDef (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_step_6378 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_step_31698 : ∀ b : Bool × (w.D → Fin H'), T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    AuxNs966 w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  aux_sym_9587 i := !![1, -T.aux_sym_118 (w.auxDef_10354 β (T.algHomDef_110 β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  aux_sym_6434 i j hij h := hij (T.injective_of_alg_hom_card_lem β hD hk x (by simpa [eq_comm] using h))
  aux_sym_7599 v i j := AuxNs1686.number_field_le_lem_16 (L := L) (by omega) (h_step_6378 _) i j
  fld_2061 := rfl
  aux_sym_8746 i := aux_sym_1917.F (Setoid.ker (T.aux_sym_2277 β N' (w.auxDef_10354 β (T.algHomDef_110 β hk x i).1)))
  fld_1515 i := ((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).move ((T.algHomDef_110 β hk x i).2 : auxDef_4947).1
  plus i := ⟨aux_lem_15041 (T.of_alg_hom_lem_167 β _), AuxNs6106.of_nnreal_lem_85 (w := w) (Y := Y) (N' := N') hθ _⟩
  aux_sym_9458 i := ⟨T.log_sqrt_le_of_alg_hom_lem_3 β hY hN _, AuxNs6106.log_sqrt_le_of_nnreal_lem (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using h_step_31698 _

theorem number_field_le_of_alg_hom_card_lem_2 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y)
    (h2 : 2 * w.aux_sym_9065 * w.aux_sym_10653 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.auxDef_7095 Y S))) :
    NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact aux_sym_9833.Field.AuxNs305.AuxNs5018.number_field_le_of_alg_hom_card_lem_3 T β hc1 hd hζ hS h3 h2 b

theorem ne_zero_of_alg_hom_card_lem (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065)
    (hS : 100 ≤ S) (hc : w.aux_sym_9065 ^ 10 ≤ S) (h3 : 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y)
    (b : Bool × (w.D → Fin (w.auxDef_7095 Y S))) :
    T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0 := by
  exact aux_sym_9833.Field.AuxNs305.AuxNs5018.ne_zero_of_alg_hom_card_lem_2 T β hc1 hd hS hc h3 b

theorem iff_of_number_field_alg_hom_lem (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_step_6378 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_step_31698 : ∀ b : Bool × (w.D → Fin H'), T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.AuxStruct101 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.aux_sym_120 P n (w.auxDef_10354 β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.numberFieldMatrixAlgHomDef β N' t θ hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8606 P ↔
      auxDef_8977 (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G) (AuxStruct27.zmodPrimeDef_18 (P : ℕ) N'') (T.algHomDef_110 β hk x) := by
  exact aux_sym_9833.Field.AuxNs305.MeasureGaloisNs122.iff_of_alg_hom_subgroup_lem_3 (G := G) T β (T.numberFieldMatrixAlgHomDef β N' t θ hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x)
    (T.algHomDef_110 β hk x) (fun _ => rfl) hIn hP hn hoff

theorem eq_of_alg_hom_zmod_lem_11 (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : auxDef_8977 (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G) (AuxStruct27.zmodPrimeDef_18 (P : ℕ) N'') x) :
    T.algHomDef_110 β hk x = x := by
  unfold algHomDef_110
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, AuxStruct27.subgroupZmodPrimeDef, AuxNs6106.aux_sym_120, hij]

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
