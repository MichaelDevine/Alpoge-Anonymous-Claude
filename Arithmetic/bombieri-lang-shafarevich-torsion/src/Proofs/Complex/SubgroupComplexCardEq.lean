import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.Galois.GaloisNumberFieldMatrixEqZero

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Module AuxNs3983

namespace AuxNs6624

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ}

theorem aux_eq_lem_5015 (b : aux_sym_6119 (Fin g) N) : matrixComplexDef_182 N X.Ω b = aux_sym_167 X.Ω N (aux_sym_9366 b) := by
  funext a
  have e : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  rw [matrixComplexDef_182, aux_eq_lem_13289 X.aux_sym_5808, aux_sym_167, e]

theorem aux_lem_6700 (N₀ : N ≠ 0) (b : aux_sym_6119 (Fin g) N) : auxDef_12758 X.lattice N (aux_sym_9366 b) := fun l hl => by
  obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_21247 (MvpolyMatrixNs52.aux_mem_lem_1292 N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, aux_sym_4960, aux_sym_4960, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem aux_lem_15596 (N₀ : N ≠ 0) (hN : Even N) (b : aux_sym_6119 (Fin g) N) :
    AuxNs3529 X.Ω X.lattice (N ^ 2) (matrixComplexDef_182 N X.Ω b) :=
  aux_eq_lem_5015 b ▸ aux_lem_9695 hN (aux_lem_6700 N₀ b)

theorem aux_ne_zero_lem_853 (X : AuxNs3983 g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : aux_sym_9092 (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.eq_zero_of_subgroup_complex_lem n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.eq_zero_of_subgroup_complex_lem n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem of_subgroup_lem_9 {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end AuxNs6624

open AuxNs6624 in
theorem aux_sym_6098 : AuxNs6624 := by
  unfold AuxNs6624 subgroupComplexDef_15
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := aux_ne_zero_lem_853 X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have aux_sym_10934 : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, AuxNs2310 σ.1 (X.action σ) (matrixComplexDef_182 N X.Ω b) (c • matrixComplexDef_182 N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_31 (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [aux_eq_lem_5015]; exact hc _ (aux_lem_6700 N₀ b)⟩
  have ne : ∀ a, ∃ b, matrixComplexDef_182 N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact aux_ne_zero_lem_1156 X.aux_sym_5808 hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, aux_lem_15596 N₀ hN, H, H₀, aux_sym_10934⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := of_subgroup_lem_9 _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * auxDef_13393 g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, aux_sym_5214, mem, -⟩ := galois_finrank_le_of_subgroup_lem _ c₀
  refine ⟨L, _, ‹_›, i, aux_sym_5214.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (matrixComplexDef_182 N X.Ω b a / matrixComplexDef_182 N X.Ω b₀ a) = matrixComplexDef_182 N X.Ω b a / matrixComplexDef_182 N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := aux_sym_10934 σ hσ
    obtain ⟨κ, aux_sym_6518, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (matrixComplexDef_182 N X.Ω b' a) = κ * (c • matrixComplexDef_182 N X.Ω b') a :=
      hκ _ _ (aux_lem_15596 N₀ hN b')
        ((matrixSubmoduleComplexDef_3 X.Ω X.lattice (N ^ 2)).smul_mem c (aux_lem_15596 N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ aux_sym_6518, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, matrixComplexDef_182 N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end AuxNs4304.AuxNs98
