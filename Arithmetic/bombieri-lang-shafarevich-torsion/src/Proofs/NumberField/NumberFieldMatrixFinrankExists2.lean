import Proofs.Matrix.MatrixComplexComputable
import Proofs.Matrix.MatrixSubmoduleLinearMapEq6
import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq2
import Proofs.NumberField.NumberFieldMatrixFinrank
import Proofs.NumberField.NumberFieldMatrixLinearMapEq

namespace AuxNs4304

open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField

theorem exists_of_number_field_matrix_lem {K M : AuxStruct297} [NumberField K] [NumberField M] {A : AuxNs4256 K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : aux_sym_3254 X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, aux_sym_3254 X π (matrixComplexDef_25 W) ψ l ∧ ∀ γ, aux_sym_10258 ε π φ γ → aux_sym_10258 ε π ψ γ := by
  let q := auxDef_5869 h
  have rr : ∀ a, aux_sym_816 q.symm (aux_sym_816 q a) = a := aux_eq_lem_9121 q.symm
  have l₁ : matrixComplexDef_58 (matrixComplexDef_25 W) (blockDiagonal' fun _ : Fin 4 => W) (aux_sym_816 q.symm) := by
    simpa [matrixComplexDef_25, q] using of_matrix_complex_lem_116 q.symm (matrixComplexDef_25 W)
  have mem : ∀ a ∈ aux_sym_1701.AuxStruct291 _, ∀ k, aux_sym_3763 k (aux_sym_816 q.symm a) ∈ aux_sym_1701.AuxStruct291 _ := fun a o => aux_iff_lem_672.1 (aux_mem_lem_990 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ aux_sym_3763 x.1 ∘ₗ aux_sym_816 q.symm, ⟨z.aux_sym_8675, aux_lem_14191 q (aux_lem_22501 fun _ => z.sg), ⟨fun x => of_matrix_linear_map_lem_5
    (of_matrix_linear_map_lem_5 l₁ (aux_lem_31260 x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← aux_eq_lem_918 q.symm a b, sum_eq_lem_182]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.aux_sym_1139 fun i => x (k, i)
    exact ⟨aux_sym_816 q (aux_sym_229 a), fun y => (congrArg (fun b => φ y.2 (aux_sym_3763 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q (aux_iff_lem_672.2 fun k => z.low (aux_sym_3763 k (aux_sym_816 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, aux_sym_2424⟩ := k N U d u
  refine ⟨aux_sym_816 q ∘ₗ linearMapDef_36 (fun _ => U') ∘ₗ aux_sym_816 q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, eq_of_linear_map_lem_47, u₁]
  · have := aux_mem_lem_990 q ((aux_iff_lem_672 (a := linearMapDef_36 (fun _ => U') (aux_sym_816 q.symm a) - aux_sym_816 q.symm a)).2 fun k => by
      rw [map_sub, eq_of_linear_map_lem_47]
      exact aux_sym_2424 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, aux_eq_lem_9121] at this

theorem le_of_log_lem_11 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem aux_lem_18434 {K L : AuxStruct297} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : AuxNs181 L, aux_decl_496 Y.Φ (AuxNs1944.aux_sym_81 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (aux_sym_4978 : ∀ (w : AuxNs5604 L) (E : AuxNs79 w) (γ : AuxNs181 L), n < E.p → ringHomPrimeNormDef_7 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      aux_decl_496 Y.Φ (AuxNs1944.aux_sym_81 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : numberFieldFinrankDef_82 n P) :
    ∃ Λ, P Λ ∧ linearMapComplexDef_27 Λ (auxDef_170 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := aux_sym_2264.aux_lem_16956 (Φ := Y.Φ.comp (AuxNs1944.aux_sym_81 le)) Y.aux_sym_5355 fun γ a _ o => by
    obtain ⟨c, q⟩ := aux_sym_7528.aux_eq_lem_1995 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := aux_sym_2264.complex_lem_375 Y.aux_sym_5355 a
    refine ⟨c, fun c0 => (aux_sym_2264.tor Y.aux_sym_5355).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : AuxNs372.dim B = g := (b₁.dim (aux_sym_2264.tor Y.aux_sym_5355)).trans (by simp)
  obtain ⟨a⟩ := aux_lem_22947 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L aux_sym_4014))
  obtain ⟨T, hT⟩ := b₁.exp (aux_sym_2264.tor Y.aux_sym_5355) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : AuxNs79 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.aux_iff_lem_249 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.aux_iff_lem_249 _).1 ((AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (aux_sym_4978 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]; rfl) o⟩⟩

def auxDef_5965 (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem aux_lem_29976 : matrixComplexComputableDef_3 := by
  have hc : Computable auxDef_5965 := by
    unfold auxDef_5965
    fun_prop
  have ht := computable_lem_507
  refine ⟨fun n => auxDef_5965 n + 3 ^ (auxDef_5311 (auxDef_5965 n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ := aux_lem_6728 (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := matrix_complex_iff_of_linear_map_lem k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (aux_lem_14224 K (aux_sym_3836 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have aux_sym_4293 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have aux_sym_1337 : Q * N = 1 := eq_of_matrix_complex_lem_294 (Λ := u.ker) aux_sym_4293 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, aux_sym_1337, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
  obtain ⟨φ', z', aux_sym_4565⟩ := exists_of_number_field_matrix_lem z
  have aux_sym_3753 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) (by norm_num) aux_sym_3753
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) h_step_21241
  obtain ⟨K₂, _, le₂, aux_sym_5474, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))).comp (AuxNs1944.aux_sym_81 le₁)) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ h_step_21241).2.le.trans (Nat.pow_le_pow_right h_step_21241.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, h_step_54887, hY⟩ := aux_lem_5303 z' (le₁.trans le₂) fun γ =>
    aux_sym_4565 _ (z₁ _ ⟨(h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_step_29018, h_step_55231, h_step_14713⟩ := number_field_finrank_iff_of_finset_lem Y.Φ (aux_eq_zero_lem_1411 h32).1 ((aux_eq_zero_lem_1411 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.aux_sym_7835.cont _ h32)
  have deg : finrank ℚ L ≤ auxDef_5965 n := (h_step_55231.trans (Nat.mul_le_mul_left _ (aux_sym_5474.trans
    (Nat.mul_le_mul_left _ (aux_sym_3360.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have aux_sym_7269 : 32 * n + 2 ≤ auxDef_5965 n := le_add_self
  have aux_sym_6437 {w : AuxNs5604 K} (E : AuxNs79 w) (lt : n < E.p) {γ : AuxNs181 K} (h : ringHomPrimeNormDef_7 E.e 1 γ.1) (a : ℕ) (R : AuxNs372.AuxStruct92 (aux_sym_3836 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := aux_lem_15662 K n
  have aux_sym_8326 := ideal_log_le_of_finrank_lem deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : AuxNs79 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.aux_iff_lem_249 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_step_46062 γ (AuxNs119.aux_eq_lem_4481 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))) h aux_sym_3753)
    have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 fun R => aux_sym_6437 E (s₁ w hw F) h _ R (odd 3)
    exact (h_step_14713 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (aux_sym_6437 E (s₁ w hw F) h) _ (odd 5))
  exact h_step_54887 ▸ aux_lem_18434 Y h_step_29018 (fun γ => (h_step_14713 (AuxNs1944.aux_sym_81 h_step_29018 γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (le_of_log_lem_11 hK s₂ aux_sym_8326)⟩ (le_add_right (le_trans (by omega) aux_sym_7269)) (fun w E γ lt h =>
      hY (AuxNs1944.aux_sym_81 h_step_29018 γ) _ E.prime.out (aux_sym_6437 (w := AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) aux_sym_7269)) lt) h)) hP

end AuxNs4304
