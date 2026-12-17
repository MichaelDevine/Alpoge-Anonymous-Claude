import Proofs.General.AuxLemmas1399
import Proofs.WittVector.WittMatrixDet15
import Proofs.Topology.TendstoNhdsFilter20
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureFilterContinuousEq

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 zmodDef_125)

private theorem matrix_iff_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (AuxNs265 p)) (c : σ → AuxNs265 p) (hc : ∀ α, IsUnit (c α)) :
    AuxNs564 (Matrix.of fun α l => c α * w α l) ↔ AuxNs564 w := by
  let v : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold AuxNs564
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold AuxNs564
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem aux_iff_lem_1503 (w : σ → 𝒜 → A.AuxStruct4) (u : σ → A.AuxStruct4)
    (hu : ∀ α, IsUnit (P.2 (u α))) : AuxNs6901 P (auxDef_2502 u w) ↔ AuxNs6901 P w := by
  have h := matrix_iff_of_prime_lem (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [AuxNs6901, auxDef_2502, map_mul] using h

omit [DecidableEq σ] in
private theorem iff_of_nnreal_lem_8 (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (u : σ → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.AuxNs4076 P Z (auxDef_2502 u w) a y e p ↔ S.AuxNs4076 P Z w a y e p := by
  have aux_sym_2202 : AuxNs6901 P w → ∀ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) Z E p →
      S.aux_sym_283 (auxDef_2502 u w) a P E = S.aux_sym_283 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).aux_sym_5969.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [AuxNs218.aux_sym_283, auxDef_2502, map_mul] using h
  rw [AuxNs218.AuxNs4076, AuxNs218.AuxNs4076, aux_iff_lem_1503 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← aux_sym_2202 hw E hE]
    exact h E hE
  · rw [aux_sym_2202 hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_eq_lem_160 (w : σ → 𝒜 → A.AuxStruct4) (c : A.AuxStruct4) (α γ β : σ) (l : 𝒜) :
    (P.2 (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [auxDef_653, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem aux_lem_29548 [Finite σ] (w : σ → 𝒜 → A.AuxStruct4) (c : A.AuxStruct4) {α γ : σ} (hαγ : α ≠ γ)
    (hw : AuxNs6901 P w) : AuxNs6901 P (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [AuxNs6901, AuxNs564, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_eq_lem_160,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem of_nnreal_lem_133 (hPK : AuxNs2398) (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.AuxNs4076 P Z w a y e p) :
    S.AuxNs4076 P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem of_nnreal_lem_174 (hPK : AuxNs2398) (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.AuxStruct4) {α γ : σ} (hαγ : α ≠ γ)
    (h_step_21305 : ∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l)
    (h : S.AuxNs4076 P Z w a y e p) :
    S.AuxNs4076 P Z (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨aux_lem_29548 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).aux_sym_4519 _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_step_21305]
  exact h E hE

theorem aux_lem_13311 : auxDef_3286 := by
  intro hPK h_step_11714 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iff_of_nnreal_lem_8 S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_step_39214 hM h_step_19339 h
  have h_step_34140 : IsUnit ((N : AuxNs265 P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_step_19339
  have hN : IsUnit (P.2 (-(N : A.AuxStruct4))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left h_step_34140).neg
  have aux_sym_6589 : IsUnit (P.2 (v : A.AuxStruct4)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right h_step_34140
  have h_step_21305 : ∀ l, aux_sym_5807 (fun j => aux_sym_3699 (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      aux_sym_5807 (fun j => aux_sym_3699 (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (h_step_11714 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_step_39214) h2
    · exact zero_le
    · exact le_rfl
  have h2 := of_nnreal_lem_133 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iff_of_nnreal_lem_8 S P hP Z _ (Function.update 1 α (-(N : A.AuxStruct4)))
    (aux_sym_3699 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := of_nnreal_lem_174 S P hPK hP Z _ _ y e p 1 hαγ h_step_21305 h3
  have h5 := (iff_of_nnreal_lem_8 S P hP Z _ (Function.update 1 γ (v : A.AuxStruct4))
    (aux_sym_3699 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using aux_sym_6589
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_step_27436 : ((M : ℤ) : A.AuxStruct4) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [auxDef_653, auxDef_2502, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_step_12523 : β = γ
    · subst h_step_12523
      simp [hαγ, hβα, Equiv.swap_apply_right, h_step_27436]
      ring
    · simp [hβα, h_step_12523, Ne.symm hβα, Ne.symm h_step_12523, Equiv.swap_apply_of_ne_of_ne hβα h_step_12523]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs1654

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem aux_eq_lem_54 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem aux_eq_zero_lem_759 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem aux_sym_1139 (F : 𝒜' → 𝒜 → ℤ) : AuxNs3403 fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [aux_eq_lem_54]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := aux_eq_lem_54 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, aux_eq_zero_lem_759, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem aux_lem_1352 (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' aux_sym_6589
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [aux_sym_6589 (.inr b) (by simp)]
  | inr b => rfl

private theorem aux_eq_zero_lem_666 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem aux_le_lem_8283 {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (aux_sym_6589 : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have h_step_12338 : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using aux_sym_6589 (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => h_step_12338 b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem aux_sym_5285 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, aux_sym_198 w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    aux_sym_7624 (fun v => v + shift F v) (aux_sym_3491 w w')
      (auxDef_653 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (aux_sym_3491 w w')) := by
  refine ⟨aux_sym_1139 F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [aux_sym_198, auxDef_653, Fintype.sum_sum_type, aux_sym_3491, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [aux_sym_198, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [aux_sym_198, auxDef_653, Fintype.sum_sum_type, aux_sym_3491, shift]

private theorem aux_le_lem_433 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hL : L.AuxNs220) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, h_step_13317, h_step_16837, h_step_26212, -, -⟩ := hL.aux_sym_10912
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have h_step_55218 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.aux_sym_8911 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h_step_26212])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) := by
          gcongr
      _ ≤ L.π := h_step_16837
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end AuxNs1654

open AuxNs1654 in
theorem aux_lem_27744 : auxDef_3711 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z aux_sym_5944
  obtain ⟨h_step_21100, h_step_13736⟩ := aux_le_lem_433 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans h_step_21100
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ h_step_13736
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : aux_sym_4202, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) L.π ∧
      aux_sym_7624 φ (aux_sym_3491 w w')
        (auxDef_653 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.AuxStruct4)) (aux_sym_3491 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F h_step_53365 h_step_9403 using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x aux_sym_5944).2 (Set.range Sum.inl) (shift F)
        (aux_lem_1352 F) (aux_eq_zero_lem_666 F) (aux_le_lem_8283 F h_step_53365 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, aux_sym_5285 w w' top bot _ F h_step_9403⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs3618
variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
theorem aux_sym_9480 (h : L.AuxNs220) : L.U ^ 13 * L.ρ ≤ L.S.aux_sym_4644 ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.aux_sym_9049 ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * logDef_7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * aux_sym_5225 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.aux_sym_7170 / 2 := by
  have un := AuxNs4601.aux_sym_9480 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, h_step_53784⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, aux_sym_9945, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, aux_sym_9049, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have aux_sym_4540 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ aux_sym_4540 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ aux_sym_4540
  have aux_sym_6704 : 1 ≤ L.J := x1.trans h_step_53784
  have aux_sym_5328 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have aux_sym_5923 : L.U ^ 13 * L.ρ ≤ L.S.aux_sym_4644 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨aux_sym_5923, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_4540 (by norm_num))
      (h0.trans hT)) aux_sym_9049, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans aux_sym_6704) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_6704 two_ne_zero) (zero_le_one.trans (one 15))]
  · have h_step_17225 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.aux_sym_4644 := by exact_mod_cast aux_sym_5923
    have aux_sym_7269 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) aux_sym_5328
    have h_step_16186 : (1 : ℝ) ≤ L.ρ := aux_sym_7269.trans (Nat.le_ceil _)
    have aux_sym_5470 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have aux_sym_6736 : (1 : ℝ) ≤ L.S.aux_sym_4644 := by exact_mod_cast L.S.one_le
    have c0 := L.S.aux_sym_8186.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.aux_sym_4644) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_step_17225 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) aux_sym_6736]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans aux_sym_6736) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have aux_sym_5952 : L.J ≤ L.h := by
      rw [aux_sym_1884.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ aux_sym_4540 (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ aux_sym_5328 two_ne_zero)) (by linarith)
    have err : logDef_7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [logDef_7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * aux_sym_5225 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left aux_sym_5470 (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [aux_sym_1884.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [aux_sym_1884.aux_sym_7170]; ring)
end AuxNs3618

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

theorem aux_lem_11313 : auxDef_11045 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu aux_sym_3679 close aux_sym_7714
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have aux_sym_6612 : 0 ≤ r := hr ▸ aux_sym_6881 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.aux_sym_68 q).b (t • x) n = t * (A.aux_sym_68 q).b x n :=
      fun t x n => by
    rw [← (A.aux_sym_68 q).aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]
  have aux_sym_10973 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.aux_sym_68 q).b x ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) - (A.aux_sym_68 q).b x' ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem x x').2.2.2.2 _ AuxNs423.o
        ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem ((m : ℝ≥0) • y) x).2.1 (A.aux_sym_68 q).aux_eq_zero_lem_1065
    rw [(A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).aux_eq_zero_lem_492, sub_zero, sub_zero, (A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((aux_sym_6440.dist_le_lem_184 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.aux_sym_68 q).b (u i) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) := fun i => by
    have norm : aux_sym_2804 (g i • y).aux_sym_2728 = r := by
      rw [← hr, ← (A.aux_sym_68 q).dist_eq_lem_21, ← (A.aux_sym_68 q).dist_eq_lem_21, show (A.aux_sym_68 q).aux_sym_344 (g i • y) =
          g i • (A.aux_sym_68 q).aux_sym_344 y from
        (A.aux_eq_lem_8588 q (g i) y y AuxNs423.o).1, ← _root_.dist_smul (g i) ((A.aux_sym_68 q).aux_sym_344 y),
            (A.aux_eq_lem_12039 q (g i) AuxNs423.o).2]
    have own := ((A.aux_sym_68 q).dist_eq_zero_lem_4 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have aux_sym_864 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 (A.aux_sym_68 q) (g i • y) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y))
      ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • g i • y)))).1
    rw [aux_sym_6440.eq_of_nnreal_lem_268, eq_of_nnreal_lem_359, aux_sym_2604, norm, NNReal.coe_natCast] at own
    rw [norm] at aux_sym_864
    have low : m * (r ^ 2 - δ * r) ≤ (A.aux_sym_68 q).b (g i • y) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (aux_sym_3679 i) aux_sym_6612]
    have := (abs_le.1 (aux_sym_10973 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have aux_sym_4169 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at aux_sym_4169
  have fibre := (abs_le.1 (aux_sym_10973 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.aux_sym_68 q).b h ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) - ∑ i,
      (A.aux_sym_68 q).b (u i) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_7714 (∑ i, c i).coe_nonneg]
  simp only [AuxStruct6.logDef_120, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
