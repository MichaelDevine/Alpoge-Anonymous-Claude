import Proofs.NumberField.NumberFieldPadicMatrix5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_5898
open Matrix NumberField aux_sym_8460
open L (aux_sym_10576 aux_sym_2332 aux_eq_lem_10312 aux_sym_8511 aux_sym_6328 aux_sym_5935 sum_eq_of_finset_lem_161 aux_eq_zero_lem_1359 aux_eq_lem_3627 aux_eq_lem_351)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816)
section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {T : Submodule ℂ (aux_sym_3583 n ℂ)} (R : AuxNs2394 L T) {e ε π : aux_sym_5046 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : aux_sym_3377 L L₁ J J' ε) {Y : aux_sym_3583 m ℂ} {u : aux_sym_3583 n ℂ}
include p
end
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
theorem aux_decl_792 [aux_sym_4729.T.Sc] (aux_sym_9828 : aux_sym_6671.aux_sym_6929.T.auxDef_11408) (aux_sym_2638 : numberFieldFinrankRingHomDef_21) (aux_sym_1194 : auxDef_3310) (aux_sym_8633 : aux_sym_4436) : aux_sym_6671.aux_sym_6929.T.aux_sym_3096 := by
  intro c c₁
  refine (aux_sym_9828 c₁).aux_lem_508 fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e aux_sym_1545 pa aux_sym_10448
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := aux_decl_204 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have q0 := κ.b.aux_sym_10091.2.1
  have aux_sym_10625 : aux_sym_9701 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (aux_sym_135 (aux_sym_8218 y')) := aux_eq_lem_10227 (Rat.castHom ℂ) y'
  have aux_sym_4386 : IsNilpotent (ad κ.D₁.L ℂ (aux_sym_135 (aux_sym_8218 y'))) := aux_sym_10625 ▸ aux_sym_1545.map (Rat.castHom ℂ).mapMatrix
  have ce := aux_lem_4078 s.R' p (aux_sym_3994 s aux_sym_8633) aux_sym_4386 (aux_sym_10625 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')) = κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y') := fun σ =>
    (eq_of_matrix_lem_783 σ _ (aux_sym_135 (aux_sym_8218 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => aux_decl_198 s.R' (p.map σ) (r := aux_sym_8218 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.aux_sym_10091.2.2.1.2.2.2.1 _ s.aux_sym_638.2.1.pt.1.1)) (by
      rw [AuxNs6178.x', aux_sym_816, L.eq_of_matrix_lem_759, show Matrix.map _ Complex.ofReal = (aux_sym_7081 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [aux_sym_7081],
        mulVec_mulVec, ← of_matrix_lem_197, aux_sym_9285 p κ.b.aux_sym_4775.2.2.2.1]
      exact aux_mem_lem_1712 s.R' (p.map σ).e (L.aux_lem_3956.2 fun φ =>
        L.aux_lem_33201.1 s.aux_sym_638.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (aux_sym_152 s κ.b.rat.1 σ) (aux_sym_152 s κ.b.rat.2.1 σ) k (s.aux_sym_638.2.1.pr k).2.2.2.2.1
  have aux_sym_2268 : ∀ (l : aux_sym_7730) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (aux_sym_6817 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [aux_sym_4990.aux_sym_887 _ h]; exact one_le_pow₀ (aux_decl_269 l)
    have h_step_42991 : AuxNs34 (aux_sym_10744 l) 1 (Rat.castHom ℚ_[l] ∘ aux_sym_7755 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have aux_sym_5223 : Rat.castHom ℚ_[l] ∘ y' = (aux_sym_8265 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ aux_sym_7755 y) := e ▸ eq_of_matrix_lem_783 _ _ _
    rw [show aux_sym_135 (aux_sym_8218 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, aux_sym_1615, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine le_of_ring_hom_complex_lem_4 κ aux_sym_1194 m (by positivity) ce (fun z => aux_sym_5843 (sp l m k ((κ.on l m).2.2.1 ▸ aux_sym_1615) _ z ?_) ?_) σ j
      · rw [aux_sym_5223, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ aux_sym_8736.aux_sym_317 kK.1.2.1.1 h_step_42991 one_pos.le one_pos.le
      · rw [pow_mul', ← aux_sym_4990.aux_sym_887 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine aux_sym_2926 κ aux_sym_1194 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [aux_sym_5223]
      refine (aux_sym_8736.aux_sym_317 ((tr.2.2 l).1 m).1 h_step_42991 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← aux_lem_13091 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have aux_sym_6147 : ∀ k, (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      aux_decl_130 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * aux_sym_6817 D.L (s.R'.π j) (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (aux_sym_6147 k)
        (aux_decl_130 (A := aux_sym_9261 D.L ℂ) (fun _ _ => intCast_mem _ _) (aux_decl_130 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.aux_sym_638.2.1.pr j).2.2.1 a b)) aux_sym_6147) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * aux_sym_6817 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y')) := fun φ => by
      obtain ⟨σ, h⟩ := aux_sym_2639.aux_sym_1633.ring_hom_complex_eq_lem_27 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.aux_sym_638.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [eq_of_ring_hom_complex_lem_79, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := aux_sym_2638 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (aux_sym_2268 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) aux_sym_10448 Module.finrank_pos.ne').not_ge this)
  have t := aux_sym_208 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y') = 0 := L.aux_eq_zero_lem_300 D.mem (eq_of_matrix_lem_323 s.R' (fun b w => by rw [zero_mulVec, (s.R'.aux_sym_7358 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.aux_sym_7358 _ t).2 k).1, nil' p aux_sym_4386 (s.R'.aux_sym_3763 k).1 ((s.R'.aux_sym_7358 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (aux_lem_18279 κ.b fun σ => by rw [← sY, u, aux_sym_4990.aux_decl_40]) k))
  have : aux_sym_7755 y = 0 := by rw [← one_mulVec (aux_sym_7755 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end aux_sym_6671.aux_sym_6929.aux_sym_5898
