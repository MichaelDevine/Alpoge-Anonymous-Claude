import Proofs.NumberField.NumberFieldMvpolyMatrix67
import Proofs.Matrix.MatrixAlgHomComplexIff

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.N
open aux_sym_9078.aux_sym_956 aux_sym_5167.aux_sym_6953 Matrix Complex

section
open AuxNs4304 NumberField Module

def auxDef_6235 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  aux_sym_5756 g * (aux_sym_327 G (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g)).factorial
def aux_decl_72 (G : ℕ → ℕ) (g : ℕ) : ℕ := AuxNs6749.bound G (size (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g))
def finsetSumDef_97 (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (aux_decl_72 G g), G n + 1
def finsetSumDef_77 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  aux_decl_72 G g * (AuxNs2315.auxDef_629 (auxDef_3319 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (aux_decl_72 G g), G n

theorem aux_lt_lem_1172 (G : ℕ → ℕ) (g : ℕ) : 0 < auxDef_6235 G g := by unfold auxDef_6235 aux_sym_5756; positivity

theorem aux_lem_5701 {G : ℕ → ℕ} (h : AuxNs2565.AuxNs2475 G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : auxDef_6235 G g ∣ M) : AuxNs1855 g M fun d => finsetSumDef_77 G g M * d ^ finsetSumDef_97 G g := by
  have aux_sym_3759 : aux_sym_5756 g ≠ 0 := by unfold aux_sym_5756; positivity
  have aux_sym_7669 : 4 ∣ aux_sym_5756 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := finset_sum_mem_lem_29 h aux_lem_20555 aux_lem_23505 aux_lem_4284
    (aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284) (even_iff_two_dvd.2 (dvd_trans (by norm_num) aux_sym_7669))
    ((matrix_complex_lem_24 g).aux_lem_25421 aux_lem_27458 aux_lem_17252 aux_sym_3759) M0 hM
    ((matrix_complex_lem_24 g).aux_lem_32612 aux_lem_27458 aux_lem_17252 aux_lem_12432 aux_lem_14184 aux_lem_2177 (by positivity) M0 aux_sym_7669
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [finsetSumDef_77, finsetSumDef_97, ← aux_decl_72, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem aux_lem_11815 {aux_sym_5807 B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < aux_sym_5807 g)
    (h : ∀ g M, M ≠ 0 → aux_sym_5807 g ∣ M → AuxNs4304.AuxNs1855 g M fun d => A' g M * d ^ B' g) : numberFieldFinrankComplexDef_8 aux_sym_5807 A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => aux_eq_lem_4515 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← eq_of_complex_lem_256]
    refine Eq.trans ?_ (aux_lem_5761 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AuxNs2092.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, aux_sym_9136 M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
      have h1 : algebraMap k ℂ (y i) = aux_sym_9136 M τ i / aux_sym_9136 M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := aux_ne_zero_lem_866 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : aux_sym_10374 g M => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (aux_sym_78 (g := g) (M := M)).symm y]
    refine AuxNs4304.eq_of_number_field_lem_40 fun v c => ?_
    have aux_sym_6589 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, aux_sym_6589, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem aux_lem_21627 : numberFieldFinrankComplexDef_8 (auxDef_6235 AuxNs4386.size) (finsetSumDef_77 AuxNs4386.size) (finsetSumDef_97 AuxNs4386.size) :=
  aux_lem_11815 (aux_lt_lem_1172 _) (aux_lem_5701 AuxNs4386.aux_sym_2743)

end aux_sym_9078.N
