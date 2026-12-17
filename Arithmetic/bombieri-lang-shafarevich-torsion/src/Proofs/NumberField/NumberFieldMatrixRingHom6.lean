import Proofs.Galois.GaloisNumberFieldMatrixEqZero
import Proofs.NumberField.NumberFieldMatrixDet19

namespace AuxNs4304.AuxNs98.AuxNs303

open AuxNs2092.K aux_sym_1701 Module

open private AuxNs3983.aux_lem_6728 from Proofs.Galois.GaloisNumberFieldMatrixEqZero

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {h_step_50521 : AddSubgroup (aux_sym_9092 (Fin g))}
  {F F' : V (Fin g) → ℂ}

theorem aux_lem_10683 {q : ℕ} (h : AuxNs3529 Ω h_step_50521 q F) (n : ℕ) : AuxNs3529 Ω h_step_50521 (n * q) (F ^ n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 1, differentiable_const 1, fun x => ?_⟩, fun l _ => funext fun x => ?_⟩
    · simp [aux_sym_6445.aux_eq_lem_5043]
    · simp [aux_sym_79, aux_sym_6445.aux_eq_lem_5043]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem of_complex_lem_882 {q : ℕ} (h : AuxNs3529 Ω h_step_50521 q F) (c : ℂ) :
    AuxNs3529 Ω h_step_50521 q fun a => c * F a :=
  (matrixSubmoduleComplexDef_3 Ω h_step_50521 q).smul_mem c h

theorem of_complex_lem_174 {σ : RingAut ℂ} {u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ h_step_50521)} (c : AuxNs2310 σ u F F')
    (n : ℕ) : AuxNs2310 σ u (F ^ n) (F' ^ n) := fun a =>
  (c a).imp fun _ h => ⟨h.1, fun a' e => by rw [Pi.pow_apply, map_pow, h.2 a' e, Pi.pow_apply]⟩

theorem exists_of_ring_hom_subgroup_lem (H : Subgroup (RingAut ℂ)) {L : Type} [Field L] (i : L →+* ℂ)
    (fix : ∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) {ι : Type} (v : ι → ℂ)
    (h : ∀ σ ∈ H, ∃ μ : ℂ, ∀ t, σ (v t) = μ * v t) : ∃ y, AuxNs352 i y v := by
  by_cases z : ∀ t, v t = 0
  · exact ⟨0, 1, one_ne_zero, funext fun t => by simp [z t]⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 z
  have mem (t : ι) : v t / v t₀ ∈ i.range := fix _ fun σ hσ => by
    obtain ⟨μ, hμ⟩ := h σ hσ
    have μ₀ : μ ≠ 0 := by
      rintro rfl
      exact h₀ ((map_eq_zero σ).1 (by rw [hμ, zero_mul]))
    rw [map_div₀, hμ, hμ, mul_div_mul_left _ _ μ₀]
  choose y hy using mem
  refine ⟨y, v t₀, h₀, funext fun t => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

theorem aux_lem_7612 (hΓ : Γ.index ≠ 0) (K : Subgroup Γ) (hK : K.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), ∀ {ι : Type} (v : ι → ℂ),
      (∀ σ ∈ K, ∃ μ : ℂ, ∀ t, σ.1 (v t) = μ * v t) → ∃ y, AuxNs352 i y v := by
  have : (K.map Γ.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK hΓ⟩
  obtain ⟨L, hL, hN, -, i, -, fix, -⟩ :=
    galois_finrank_le_of_subgroup_lem (K.map Γ.subtype).normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨L, hL, hN, i, fun v aux_sym_6589 => exists_of_ring_hom_subgroup_lem _ i fix v fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hσ)
  exact aux_sym_6589 τ hτ

theorem subgroup_ne_zero_lem (X : AuxNs3983 g k Γ) (b : aux_sym_9092 (Fin g)) :
    ∃ S : Subgroup Γ, S.index ≠ 0 ∧ ∀ σ ∈ S, X.action σ (b : aux_sym_9092 (Fin g) ⧸ X.lattice) = b := by
  obtain ⟨n, n₀, hn⟩ := X.aux_ne_zero_lem_470 b
  let : MulAction Γ (aux_sym_9092 (Fin g) ⧸ X.lattice) :=
    { smul σ y := X.action σ y
      one_smul y := congr($(map_one X.action) y)
      mul_smul σ τ y := congr($(map_mul X.action σ τ) y) }
  have fin : {y : aux_sym_9092 (Fin g) ⧸ X.lattice | n • y = 0}.Finite :=
    Set.finite_of_encard_le_coe (X.eq_zero_of_subgroup_complex_lem n₀)
  have sub : MulAction.orbit Γ (b : aux_sym_9092 (Fin g) ⧸ X.lattice) ⊆ {y | n • y = 0} := by
    rintro _ ⟨σ, rfl⟩
    change n • X.action σ (b : aux_sym_9092 (Fin g) ⧸ X.lattice) = 0
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hn, map_zero]
  refine ⟨MulAction.stabilizer Γ (b : aux_sym_9092 (Fin g) ⧸ X.lattice), ?_, fun σ hσ => hσ⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (fin.subset sub)).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

theorem aux_lem_23551 (X : AuxNs3983 g k Γ) {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.AuxNs5205 r F)
    (hG : X.AuxNs5205 s G) (ne : ∀ a, ∃ l, F l a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (β : ℂ), (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ a, X.AuxNs5938 a → (∃ x, AuxNs352 i x (F · a)) ∧ (∃ y, AuxNs352 i y (G · a)) ∧
        ∃ w, AuxNs352 i w (Sum.elim (fun l => F l a ^ s ^ 2) fun j => β * G j a ^ r ^ 2) := by
  obtain ⟨HF, h_step_16175, h_step_20790⟩ := hF.aux_sym_10934
  obtain ⟨aux_sym_4730, h_step_30286, hHG⟩ := hG.aux_sym_10934
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have h_step_22856 (l : ι) : AuxNs3529 X.Ω X.lattice ((r * s) ^ 2) (F l ^ s ^ 2) := by
    rw [show (r * s) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact aux_lem_10683 (hF.form l) _
  have aux_sym_8378 (j : κ) : AuxNs3529 X.Ω X.lattice ((r * s) ^ 2) (G j ^ r ^ 2) := by
    rw [show (r * s) ^ 2 = r ^ 2 * s ^ 2 by ring]
    exact aux_lem_10683 (hG.form j) _
  have smul_pow (d : ℂ) (n : ℕ) (H : V (Fin g) → ℂ) : (d • H) ^ n = d ^ n • H ^ n :=
    funext fun x => by simp [mul_pow]
  obtain ⟨β, K, hK, hβ, key⟩ : ∃ (β : ℂ) (K : Subgroup Γ), K.index ≠ 0 ∧ (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ σ ∈ K, ∃ d d' : ℂ, (∀ l, AuxNs2310 σ.1 (X.action σ) (F l) (d • F l)) ∧
        (∀ j, AuxNs2310 σ.1 (X.action σ) (G j) (d' • G j)) ∧ σ.1 β * d' ^ r ^ 2 = β * d ^ s ^ 2 := by
    by_cases hz : ∀ j a, G j a = 0
    · refine ⟨0, HF ⊓ aux_sym_4730, Subgroup.index_inf_ne_zero h_step_16175 h_step_30286, Or.inr hz, fun σ hσ => ?_⟩
      obtain ⟨d, -, hd⟩ := h_step_20790 σ hσ.1
      obtain ⟨d', -, hd'⟩ := hHG σ hσ.2
      exact ⟨d, d', hd, hd', by simp⟩
    push Not at hz
    obtain ⟨j₀, a₀, h₀⟩ := hz
    obtain ⟨b, hb⟩ : ∃ b, G j₀ (aux_sym_152 b) ≠ 0 := by
      by_contra hb
      push Not at hb
      exact h₀ (congrFun (aux_eq_zero_lem_960 X.aux_sym_5808 (hG.form j₀).1 hb) a₀)
    obtain ⟨l₁, hl₁⟩ := ne (aux_sym_152 b)
    obtain ⟨S, S₀, hS⟩ := subgroup_ne_zero_lem X b
    refine ⟨F l₁ (aux_sym_152 b) ^ s ^ 2 / G j₀ (aux_sym_152 b) ^ r ^ 2, HF ⊓ aux_sym_4730 ⊓ S,
      Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero h_step_16175 h_step_30286) S₀,
      Or.inl (div_ne_zero (pow_ne_zero _ hl₁) (pow_ne_zero _ hb)), fun σ hσ => ?_⟩
    obtain ⟨d, d₀, hd⟩ := h_step_20790 σ hσ.1.1
    obtain ⟨d', h_step_16849, hd'⟩ := hHG σ hσ.1.2
    obtain ⟨c, c₀, hc⟩ := AuxNs3983.aux_lem_6728 ((r * s) ^ 2) (hS σ hσ.2)
    have aux_sym_8653 := hc _ _ ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem (d ^ s ^ 2) (h_step_22856 l₁))
      (smul_pow d _ (F l₁) ▸ of_complex_lem_174 (hd l₁) (s ^ 2))
    have h_step_37178 := hc _ _ ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem (d' ^ r ^ 2) (aux_sym_8378 j₀))
      (smul_pow d' _ (G j₀) ▸ of_complex_lem_174 (hd' j₀) (r ^ 2))
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, map_pow] at aux_sym_8653 h_step_37178
    refine ⟨d, d', hd, hd', ?_⟩
    rw [map_div₀, map_pow, map_pow, aux_sym_8653, h_step_37178]
    field_simp
  obtain ⟨L, hL, hN, i, hi⟩ := aux_lem_7612 hΓ K hK
  refine ⟨L, hL, hN, i, β, hβ, fun a ha => ⟨hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_⟩⟩
  · obtain ⟨d, -, hd, -, -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ r hF.ne_zero hF.even
    refine ⟨κ * d, fun l => ?_⟩
    rw [hκ _ _ (hF.form l) ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem d (hF.form l)) (hd l)]
    simp [mul_assoc]
  · obtain ⟨-, d', -, hd', -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ s hG.ne_zero hG.even
    refine ⟨κ * d', fun j => ?_⟩
    rw [hκ _ _ (hG.form j) ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem d' (hG.form j)) (hd' j)]
    simp [mul_assoc]
  · obtain ⟨d, d', hd, hd', eβ⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ (r * s) rs₀ (hF.even.mul_right s)
    refine ⟨κ * d ^ s ^ 2, ?_⟩
    rintro (l | j)
    · have e := hκ _ _ (h_step_22856 l) ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem (d ^ s ^ 2) (h_step_22856 l))
        (smul_pow d _ (F l) ▸ of_complex_lem_174 (hd l) (s ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inl, e]
      ring
    · have e := hκ _ _ (aux_sym_8378 j) ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem (d' ^ r ^ 2) (aux_sym_8378 j))
        (smul_pow d' _ (G j) ▸ of_complex_lem_174 (hd' j) (r ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inr, map_mul, e]
      linear_combination (κ * G j a ^ r ^ 2) * eβ

end AuxNs4304.AuxNs98.AuxNs303
