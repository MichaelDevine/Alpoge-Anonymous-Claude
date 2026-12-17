import Proofs.WittVector.WittMatrixZmod5


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

namespace AuxNs6226
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_20222 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : AuxNs5727 M}
    (hC : aux_sym_6440.AuxNs3561 (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.aux_sym_9054 else N₁.aux_sym_9054))
    {y : M.F} (hk : aux_sym_6440.AuxNs5301 (N₁.up ⊞₂ N₂.up) (N₁.aux_sym_9054 ⊞₂ N₂.aux_sym_9054) y) {c : ℝ} (hF : N₁.aux_sym_122 p D c y) (t : Kˣ) :
    aux_sym_7087 (auxDef_4375 (N₁.tor p D t⁻¹) • y) (auxDef_4375 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.aux_lem_32137
  have H₁ : AuxNs3779 C fun q => q false :=
    ⟨measurable_pi_apply _, AuxNs6650.of_measurable_lem_8 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : AuxNs3779 C fun q => q true :=
    ⟨measurable_pi_apply _, AuxNs6650.of_measurable_lem_8 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : auxDef_1654 H₁ = N₁ := aux_eq_lem_10715 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : auxDef_1654 H₂ = N₂ := aux_eq_lem_10715 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (auxDef_1654 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.aux_sym_5807 _ = C.aux_sym_5807 _ ⊞₂ C.aux_sym_5807 _
    rw [← C.aux_lem_8687]
    exact congrArg C.aux_sym_5807 eL
  have aux_sym_9054 : (auxDef_1654 (H₁.add H₂)).aux_sym_9054 = N₁.aux_sym_9054 ⊞₂ N₂.aux_sym_9054 := by
    rw [← e₁, ← e₂]
    show C.aux_sym_5807 _ = C.aux_sym_5807 _ ⊞₂ C.aux_sym_5807 _
    rw [← C.aux_lem_8687, ← neg_add]
    exact congrArg (fun f => C.aux_sym_5807 (-f)) eL
  have aux_sym_10934 : (auxDef_1654 (H₁.add H₂)).AuxNs5301 y := by
    show aux_sym_6440.AuxNs5301 _ _ y
    rw [up, aux_sym_9054]
    exact hk
  have F₀ : (auxDef_1654 (H₁.add H₂)).aux_sym_122 p D 0 y := AuxNs5727.aux_sym_122.aux_lem_19617 aux_sym_10934
  have F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y := e₁ ▸ hF
  have F₂ : (auxDef_1654 H₂).aux_sym_122 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := aux_lem_26892 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [aux_eq_lem_11322 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : auxDef_4375 ((auxDef_1654 (H₁.add H₂)).tor p D t) • y = y :=
    aux_eq_lem_16080 fun a => by rw [AuxNs5727.aux_eq_lem_13575]; exact AuxNs5727.aux_lem_17870 (aux_sym_10934 a) _
  have aux_sym_3679 := aux_lem_31851 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at aux_sym_3679
  have := aux_sym_3679.symm.smul (auxDef_4375 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end AuxNs6226
end aux_sym_5167.aux_sym_10058.AuxNs4129
