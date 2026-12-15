import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMemPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ} {Γ : Subgroup (RingAut ℂ)}
  {X : PolynomialRingsNs1366 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)} {a : V (Fin g)}

theorem CoreArithmeticNs18.mono {ι : Type} {x : ι → ℂ} (p : CoreArithmeticNs18 R₀ x ν) (le : R₀ ≤ R) : CoreArithmeticNs18 R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.core_arithmetic_mem_lem_34 [IsLocalRing R] (e : X.CoreArithmeticNs1690 W N Q' Q q n) (b : CoreArithmeticNs76 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : V (Fin g) → ℂ} (hF : MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.IntegralAt r R F) (ha : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := val_le_lem_100 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.tensor_liouville_exists_of_matrix_lem
  have p : CoreArithmeticNs4 n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.core_arithmetic_exists_lem_26 (b.mono le) e.absDef_314 hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨h_step_hyp_23374, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.core_arithmetic_eq_lem_19130 e.absDef_314 b r₀ i
  have one := p.core_arithmetic_mem_lem_34 e.absDef_314 b hr (form.pow (2 * (d + (c + 1)))) (by simpa using core_arithmetic_eq_lem_14084 sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.core_arithmetic_mem_lem_34 e.absDef_314 b hr ((form.pow (2 * (c + 1))).mul (e.core_arithmetic_eq_lem_8854 r₀ hF int))
    (by simpa using core_arithmetic_eq_lem_14084 sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by positivity), Nat.cast_smul_eq_nsmul] at two
  generalize coreArithmeticDef_1590 W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize coreArithmeticDef_1590 W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) h_step_hyp_23374
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem core_arithmetic_exists_lem_88 (hr : 2 ≤ r) : IsMatrixExistsPred108 r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i, c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.matrix_linear_eq_lem_3130 b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.matrix_linear_eq_zero_of_matrix_sum_lem _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : CoreArithmeticNs18 S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S := hd ▸ e.core_arithmetic_mem_lem_34 (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : CoreArithmeticNs18 R (ψ · a) μ) : ∃ ν, CoreArithmeticNs18 R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := val_le_lem_100 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).core_arithmetic_exists_lem_110 e.absDef_314 hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').core_arithmetic_mem_lem_34 (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).core_arithmetic_exists_lem_98 e.absDef_314 hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨h_poly_hyp_58, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := core_arithmetic_exists_lem_26 hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ h_poly_hyp_58))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ h_poly_hyp_58, bound le k, i, (div_ne_zero_iff.1 i₀).1, inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.core_arithmetic_mem_lem_34 (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end CoreArithmeticNs2522
