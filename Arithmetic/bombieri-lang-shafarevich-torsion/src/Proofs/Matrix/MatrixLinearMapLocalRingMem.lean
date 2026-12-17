import Proofs.Matrix.MatrixLinearMapLocalRingMem2

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ} {Γ : Subgroup (RingAut ℂ)}
  {X : AuxNs3983 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)} {a : V (Fin g)}

theorem AuxNs48.mono {ι : Type} {x : ι → ℂ} (p : AuxNs48 R₀ x ν) (le : R₀ ≤ R) : AuxNs48 R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem AuxNs3983.AuxNs2878.aux_lem_535 [IsLocalRing R] (e : X.AuxNs2878 W N Q' Q q n) (b : AuxNs154 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : V (Fin g) → ℂ} (hF : AuxNs3529 X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.AuxNs5239 r R F) (ha : AuxNs48 R (complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := aux_lem_12667 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.aux_lem_29803
  have p : AuxNs16 n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.aux_ne_zero_lem_20 (b.mono le) e.aux_sym_5808 hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨h_step_20693, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.aux_lem_24818 e.aux_sym_5808 b r₀ i
  have one := p.aux_lem_535 e.aux_sym_5808 b hr (form.pow (2 * (d + (c + 1)))) (by simpa using aux_lem_18238 sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.aux_lem_535 e.aux_sym_5808 b hr ((form.pow (2 * (c + 1))).mul (e.of_complex_lem_306 r₀ hF int))
    (by simpa using aux_lem_18238 sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by positivity), Nat.cast_smul_eq_nsmul] at two
  generalize complexDef_335 W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize complexDef_335 W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) h_step_20693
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

theorem aux_lem_2018 (hr : 2 ≤ r) : matrixLocalRingSubringDef r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i, c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.aux_sym_2660 b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.aux_sym_2770 _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : AuxNs48 S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S := hd ▸ e.aux_lem_535 (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : AuxNs48 R (ψ · a) μ) : ∃ ν, AuxNs48 R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := aux_lem_12667 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).aux_lem_2460 e.aux_sym_5808 hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').aux_lem_535 (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).aux_eq_lem_1121 e.aux_sym_5808 hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨h_step_30717, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := aux_ne_zero_lem_20 hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ h_step_30717))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ h_step_30717, bound le k, i, (div_ne_zero_iff.1 i₀).1, inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.aux_lem_535 (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end AuxNs4304
