import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.MvPolynomial.MvpolyMatrixSubgroup24
import Proofs.MvPolynomial.MvpolyMatrixDetLe42
import Proofs.MvPolynomial.MvpolyMatrixDet253
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25
import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 Matrix MvPolynomial aux_sym_4729.B AuxNs4961
open aux_sym_9078 (aux_sym_3628 aux_sym_472 AuxNs1940 aux_sym_5591 aux_sym_9136 aux_sym_6119)
open aux_sym_3620 (E)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
theorem aux_lem_23026 (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem aux_sym_1064 {R a j k x : ℕ} (aux_sym_8675 : aux_sym_6058 R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (aux_sym_253 (aux_sym_7269 aux_sym_8675) (h.trans (aux_sym_3620.aux_le_lem_7464 j u)) l).trans_eq aux_eq_lem_6854
theorem aux_lem_13879 {D : AuxStruct54} {Λ s} (l : Λ ≤ D.aux_sym_5807 3) (h : AuxNs73 D.L D.y₀ Λ s) : aux_sym_10278.AuxNs5727 D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.aux_sym_5807 3 ⧸ Λ.subgroupOf (D.aux_sym_5807 3) => t2 _ (aux_sym_6529.AuxNs5161.aux_decl_416 q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem of_complex_prod_lem_4 {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : aux_sym_5591 a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem aux_lem_25952 {g p : ℕ} {D : AuxStruct54} {τ : _ → aux_sym_3628 g} {𝒥} (h : aux_sym_10278.aux_sym_4578 D 1 τ p 1 𝒥) (b : ℕ) : aux_sym_10278.aux_sym_4578 D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(AuxStruct23.aux_sym_5811 D).pow_mem h.aux_sym_5811.1 b, h.aux_sym_5811.2⟩, let ⟨C, c, e⟩ := h.aux_sym_2804; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem aux_lem_23857 (on : aux_sym_2281.auxDef_3747) : auxDef_6489 := by
  rintro aux_sym_5615 bal aux_sym_680 aux_sym_407 aux_sym_7605 mul aux_sym_1552 aux_sym_6211 aux_sym_10103 aux_sym_1098 sep val F aux_sym_10862 D R₀ s aux_sym_10448 ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M aux_sym_2908
  replace s := aux_lem_30134 s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, aux_sym_1701 R₀ q → aux_sym_4554 (A 1 B) q := fun h =>
    ⟨aux_sym_151 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_lem_24355 h).2)).trans l), aux_sym_151 ((aux_lem_24355 h).1.trans l)⟩
  have n0 : aux_sym_7087 D (A 1 B) := ⟨aux_sym_7269 b₀, (aux_lem_30134 s (aux_sym_151 le_rfl)).2.1, _, aux_sym_10665.P.aux_sym_4150, fun i => by
    have := (K.AuxNs366.aux_sym_1298 B _ (K.AuxNs6209.aux_sym_2284 Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast AuxNs4961.ad b₀ (j := 0) (aux_sym_151 le_rfl) (aux_sym_2745 b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, aux_sym_1323, cs, aux_sym_3452⟩ := bal D g₀ m₀ c₀ _ n0 ⟨aux_sym_151 (a1.trans l), aux_sym_151 (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := aux_sym_5615 D _ n0
  choose! τ aux_sym_4565 using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := aux_sym_1064 b₀ le_rfl le_rfl
  have aux_sym_6360 : aux_sym_3620.aux_sym_5807 g ≤ A 7 B := aux_sym_3081 b₀ ((ack_le_ack (Nat.le_succ 5) (AuxNs4961.ad b₀ (cs.1.trans r1) (aux_sym_2745 b₀ (by decide)))).trans_eq aux_eq_lem_3028.symm)
  have aux_sym_6713 := (aux_sym_1552 g _ (Nat.factorial_pos _) dvd_rfl).1
  have aux_sym_5381 : (0 : ℝ) < 1 / aux_sym_9078.N.aux_sym_27 g := one_div_pos.2 (by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 g)
  have aux_sym_3555 : ∀ k, auxDef_6406 g (A k (A 10 B)) := fun k => ⟨_, aux_sym_5381, by rw [one_div, inv_inv]; exact_mod_cast aux_sym_151 (aux_sym_1064 b₀ aux_sym_6713.red.2.2 aux_sym_6360),
    fun σ h => (aux_sym_6713.red.1 σ h).imp fun _ => aux_sym_6713.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := aux_sym_2794 cs (up r1 : _ ≤ A 10 B)
  replace aux_sym_1323 : q ≤ A 10 B := up (aux_sym_1323.trans r1)
  replace aux_sym_6360 : aux_sym_3620.aux_sym_5807 g ≤ A 10 B := up aux_sym_6360
  have aux_sym_6506 : M ≤ A 10 B := aux_sym_151 aux_sym_2908.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ aux_sym_8270 F B' := fun _ h => aux_sym_249 aux_sym_10862 (i := 0) (h.trans_eq aux_eq_lem_6854)
  have aux_sym_1403 : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => aux_lem_23026 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (aux_sym_1403 h) fun a => ex (a := a) h
  clear aux_sym_1403 r1 cs n0
  generalize A 10 B = R at *
  have aux_sym_8675 : aux_sym_6058 R := n1.1
  obtain ⟨B', aux_sym_8407, aux_sym_3836⟩ := aux_sym_680 D g m c R n1 c1 q τ q0 aux_sym_3452 aux_sym_4565
  obtain ⟨N, aux_sym_3759, aux_sym_10678, sp⟩ := sep D g m c _ (n1.mono (aux_sym_151 le_rfl)) (aux_sym_2794 c1 (aux_sym_151 le_rfl)) (aux_sym_3555 0) τ aux_sym_4565
  replace aux_sym_10678 := aux_sym_1064 aux_sym_8675 aux_sym_10678 le_rfl
  replace aux_sym_8407 := aux_sym_253 aux_sym_8675 aux_sym_8407
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * aux_sym_3620.aux_sym_5807 g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos aux_sym_3759 aux_sym_2908.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have aux_sym_1090 : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have aux_sym_3308 : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have aux_sym_9222 : 3 ∣ M' := by rw [hM]; exact (aux_sym_2908.2.1.mul_left N).mul_right _
  obtain ⟨aux_sym_1573, hT⟩ := aux_sym_1552 g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, aux_sym_6362⟩ := aux_sym_6211 g M' _ aux_sym_1573 hT
  replace e1 : e ≤ A 38 R := e1.trans ((aux_lem_23026 30 (aux_sym_1064 aux_sym_8675 le_rfl aux_sym_1090)).trans_eq aux_eq_lem_6854)
  obtain ⟨aux_sym_9404, cg⟩ := mul g M' _ aux_sym_1573.aux_sym_5190
  obtain ⟨𝒥, aux_sym_5344⟩ := aux_sym_7605 D g _ τ B' q y u aux_sym_3836 tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (aux_sym_5527 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ aux_sym_472 g M', aux_decl_789 τ γ δ :=
    ⟨(aux_sym_10278.R.aux_sym_7730 aux_sym_3836 1 ⊓ (aux_sym_472 g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (aux_sym_773 hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have aux_sym_533 := c1.1
  have nR := n1.2.1.1
  have aux_sym_7635 := aux_sym_10278.U.of_subgroup_lem_25 (aux_lem_13879 (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (aux_sym_204 (aux_sym_407 D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (aux_sym_151 le_rfl)) aux_sym_3836 (aux_sym_3555 7) (aux_sym_151 aux_sym_533) (up aux_sym_8407) (aux_sym_151 aux_sym_1323) (by positivity) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => aux_sym_10278.R.aux_decl_416 k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (aux_sym_1064 aux_sym_8675 le_rfl le_rfl)))
    (aux_sym_6529.AuxNs5161.aux_sym_5190 aux_sym_2908.1 aux_sym_2908.2.1)
  have cd : Fintype.card (aux_sym_6119 g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  have aux_sym_3389 : 0 < 8 * M' ^ 2 * (Fintype.card (aux_sym_6119 g M')).factorial := by positivity
  have aux_sym_6691 : 8 * M' ^ 2 * (Fintype.card (aux_sym_6119 g M')).factorial ≤ A 9 R := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  have ev : Even (8 * M' ^ 2 * (Fintype.card (aux_sym_6119 g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (aux_sym_6119 g M')).factorial = β at aux_sym_9404 aux_sym_3389 aux_sym_6691 ev
  have sg := fun y u => (aux_sym_4565 y u).1.1
  obtain ⟨_, -, aux_sym_3336⟩ := det_norm_ne_zero_lem aux_sym_5344 sg
  replace aux_sym_3336 := fun y u => pow_ne_zero β (aux_sym_3336 y u).1
  obtain ⟨st, -, -, nz, -⟩ := aux_sym_9078.aux_lem_5356 g M' _ aux_sym_1573.aux_sym_5190
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → aux_sym_6119 g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, aux_sym_9136 M' (τ y) (ε (ε.symm fun _ => i) l) = aux_sym_10278.aux_sym_5955 D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.aux_sym_5807 M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, aux_sym_9136 M' (τ y) (ε i l), ⟨⟨aux_sym_7635.1, aux_sym_7635.2.1, ex.1 _ (aux_sym_7635.2.2.trans
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))⟩, ex.1 _ (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => aux_iff_lem_1079.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : aux_sym_6445.aux_sym_1951 D (A 10 B₁) y := ⟨cm.1, aux_lem_25768 cm.2 (aux_sym_151 le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace aux_sym_8675 : aux_sym_6058 R' := aux_sym_8675.trans l₂
    obtain ⟨k, aux_sym_5336, aux_sym_5555, -, t, t0, aux_sym_3657⟩ := aux_sym_6362 _ _ (val D g m c _ (n1.mono l₂) (aux_sym_2794 c1 l₂) τ aux_sym_4565 y cm)
    replace e1 := e1.trans (aux_lem_23026 _ l₂)
    replace aux_sym_6691 := aux_sym_6691.trans (aux_lem_23026 _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (aux_sym_3336 y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (aux_sym_3336 y cm.1.1), fun i => ?_⟩
    have := AuxNs924.prod_lem_103 (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) fun l _ =>
      aux_eq_lem_6854 (j := 3) (k := 40) ▸ aux_sym_10103 _ k _ (aux_sym_7269 aux_sym_8675) aux_sym_5336.2.1 (aux_sym_5555.trans w) (aux_sym_3657 (ε i l)).1 (W.aux_sym_3091.mono (aux_sym_3657 _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (aux_sym_3336 y cm.1.1)]
    exact AuxNs924.aux_sym_8505 this (ex _ (up ((AuxNs924.aux_le_lem_5047 (aux_sym_7269 aux_sym_8675)).trans_eq aux_eq_lem_6854)))
  · have := aux_sym_10278.U.aux_lem_4388 aux_sym_3836 (aux_lem_25952 aux_sym_5344 β) aux_sym_1573.aux_sym_5190 (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := eq_of_complex_lem_552 aux_sym_5344 sg aux_sym_1573.aux_sym_5190 aux_sym_9222 ev aux_sym_9404 w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, aux_sym_9136 M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := aux_sym_1098 g M' _ aux_sym_1573.aux_sym_5190 D _ τ B' q _ β _ aux_sym_10448 aux_sym_3836 (aux_lem_25952 aux_sym_5344 β) (D.aux_sym_5807 3) 1 j f ⟨le_rfl, by simp⟩ (aux_iff_lem_1079.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, aux_sym_9136 M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := aux_sym_1573.base.sep _ (sg x hx) _ (sg x' hx') (of_complex_prod_lem_4 (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (aux_sym_3336 x hx))
    (aux_sym_3336 x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (aux_sym_3336 x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.aux_sym_5807 M, aux_decl_789 τ γ δ := by
    obtain k | k := aux_sym_1573.base.aux_sym_6874 δ d
    · exact sp M aux_sym_2908.1 aux_sym_2908.2.1 δ (fun i j => aux_sym_3308.trans (k i j)) x hx x' hx' e
    have aux_sym_6568 := fun x hx => AuxNs383.Top.aux_eq_lem_9749 aux_sym_9078.aux_lem_15994 δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M aux_sym_2908.1 aux_sym_2908.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => aux_sym_3308.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (aux_sym_6568 x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (aux_sym_6568 x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, aux_sym_2281.B.aux_injective_lem_323 c ((aux_sym_4565 x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (aux_sym_4565 _ ((aux_sym_6529.AuxNs5161.aux_decl_416 t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end aux_sym_4729.AuxNs4685
