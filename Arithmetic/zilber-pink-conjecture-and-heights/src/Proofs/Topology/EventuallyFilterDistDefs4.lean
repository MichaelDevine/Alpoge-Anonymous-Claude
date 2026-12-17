module

public import Proofs.Matrix.MatrixFilterDist3
public import Proofs.Finset.FinsetCardIUnion4
public import Proofs.Topology.EventuallyFilterLogEq3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (IsRat AuxNs6603 eventually_lt_lem_7 eventually_lem_13 aux_lem_1510 aux_eq_lem_14869)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_4943 eventually_dist_le_lem_9 eventually_dist_le_lem_6 aux_lem_20003)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.IsRat
export _root_.aux_sym_4249.aux_sym_1256.IsRat (aux_decl_82)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.IsRat
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
export _root_.aux_sym_4249.aux_sym_1256.AuxNs57 (aux_le_lem_709)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs57
open aux_sym_10020 AuxNs6519

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

structure AuxNs214 (d : AuxNs273 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.aux_sym_5344 16
  high : (r : ℝ) * s.aux_sym_5344 16 ≤ R + 3 * s.lam * s.t + s.aux_sym_1530 16
  fin : A.AuxNs1526 z₀
  aux_sym_5647 : auxDef_4865 z₀ (s.aux_sym_5344 16) (r * s.aux_sym_5344 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.aux_sym_181| ≤ 2 * s.aux_sym_1530 16
  aux_sym_3679 : dist z₀ (y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • G) ≤ 3 * s.aux_sym_1530 16
  red : AuxNs6603 (s.aux_sym_1530 16) fun p : aux_sym_4191 C₀ s.J =>
    dist (A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G) ≤ 3 * s.aux_sym_1530 16

theorem IsRat.aux_le_lem_620 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : AuxStruct315.val (⊤ : A.M.Sub Unit) = 1 := aux_eq_lem_4943 A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), aux_sym_7861.val_bot] at h₁
  exact zero_ne_one h₁

theorem aux_lem_30409 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, AuxNs214 d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_9 hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', eventually_lem_13, aux_lem_1510 4, eventually_le_lem_19 4, eventually_lt_lem_7, eventually_le_lem_51 1 (c + 2)]
    with s aux_sym_903 hp ht hl hti aux_sym_5952
  intro y G R D hy hG hR hD
  have hN := aux_le_lem_5672 (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have aux_sym_9572 : s.aux_sym_1530 16 ≤ 1 := by simpa [Sc.aux_sym_1530] using hti.2.2.2 (Nat.zero_le 16)
  have h_step_12408 := IsRat.aux_le_lem_620 hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have aux_sym_5406 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : aux_sym_11024 s.aux_sym_36 s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : aux_sym_11024 s.aux_sym_36 s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have aux_sym_9446 := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, h_step_50292⟩ := aux_sym_903 y _ R _ D _ hy (hG.smul hA _) (hR.trans (aux_sym_5406 (by omega)))
    (e₁.trans (aux_sym_5406 (by omega))) (hD.trans aux_sym_9446) ((e₂.trans (by simpa using aux_sym_5952)).trans aux_sym_9446)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.aux_sym_1530 16 := div_nonneg (by nlinarith) hT.le
  have aux_sym_10764 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at aux_sym_10764
  have aux_sym_8976 := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.aux_sym_1530 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.aux_sym_1530 16⌉₊ = r at aux_sym_10764 aux_sym_8976
  obtain ⟨z₀, hfin, h_step_6298, hDz, h_step_24935, h_step_47938⟩ := IsRat.aux_decl_82 hA hu hT (R' := r * s.aux_sym_1530 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have h_step_7003 := aux_eq_lem_5459 (s := s) (by linarith) 16
  have h_step_17156 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [h_step_7003], by rw [h_step_7003]; exact aux_sym_10764.le, hfin, by rwa [h_step_7003], ?_, h_step_47938,
    (dist_triangle _ u _).trans (by linarith), h_step_50292.mono h_step_17156 fun p hq => ?_⟩
  · nlinarith [aux_sym_5406 (show c + 2 ≤ c + C' + 2 by omega), aux_sym_5406 (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.auxDef_6224 p.1 (aux_sym_11024 s.aux_sym_36 s.lam • G) = aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G from
      aux_sym_6440.eq_of_nnreal_lem_495 ..] at hq
    linarith [aux_lem_20003 p.1 z₀ u, dist_triangle (A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 u)
      (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G)]

theorem eventually_dist_le_lem_20 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.aux_sym_3125 C₀ + 1) → auxDef_4947) (σ : Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)), A.AuxNs1526 z₀ →
    auxDef_4865 z₀ (s.aux_sym_5344 16) (r * s.aux_sym_5344 16) → (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (auxDef_10778 ℚ ∘ σ) →
    A.AuxNs1526 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    AuxNs6603 (s.aux_sym_1530 21) fun p : aux_sym_4191 C₀ s.J => Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : aux_sym_7243 p.1) ≠ auxDef_10778 _ (σ v)) →
      dist (A.auxDef_6224 p.1 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => g i • z₀) σ x))
        (nnrealDef_183 (A.res p.1).mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => g i • A.auxDef_6224 p.1 z₀) σ x) ≤
          s.aux_sym_1530 21 := by
  filter_upwards [eventually_le_lem_17 h₀, eventually_dist_le_lem_6 hA h₀ 21, eventually_lem_13, eventually_le_lem_19 (4 * C), eventually_lt_lem_7,
    eventually_le_lem_51 1 16] with s hs h_step_23817 hp h_step_49870 hti aux_sym_5952
  intro r z₀ g σ fin aux_sym_5647 hr hD hinj
  obtain ⟨h_step_42213, aux_sym_5417, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have h_step_7003 := aux_eq_lem_5459 hl.le 16
  have hT : s.aux_sym_1530 16 * s.lam ^ 16 = 1 := by simpa [Sc.aux_sym_1530] using aux_eq_lem_10631 hl 0 16
  have aux_sym_4786 := (hti.2.2.1 16).le
  have aux_sym_9572 : s.aux_sym_1530 16 ≤ 1 := by simpa [Sc.aux_sym_1530] using hti.2.2.2 (Nat.zero_le 16)
  have aux_sym_4395 : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, h_step_7003]; exact hti.2.2.1 16
  obtain ⟨hfin, h_step_44293⟩ := log_le_lem_269 g hA aux_sym_4395 fin aux_sym_5647 hinj
  refine ⟨hfin, h_step_44293.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.aux_sym_3125 C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [h_step_7003]
    nlinarith [mul_le_mul_of_nonneg_left h₁ aux_sym_4786, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (h_step_49870.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := sum_eq_lem_289 g (σ := σ) hA aux_sym_4395 fin aux_sym_5647
  obtain ⟨E, hE, hH, h_step_5611⟩ := aux_eq_lem_1118 hinj hU
  have h_step_10213 : E.aux_sym_5734 = 2 * r := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hE, detDef_13]
  refine (h_step_23817 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [h_step_10213]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [h_step_10213, hH]; push_cast; exact aux_sym_5417.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.aux_sym_5344 16 : ℝ) = 1 by rw [h_step_7003, mul_comm, hT],
        one_mul]; simp only [hE, detDef_13]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ aux_sym_5952) (sq_nonneg s.J)]
  · exact (dist_le_lem_363 g p.1 hinj h' hE h_step_5611 hq x hx).trans
      (by rw [h_step_7003]; exact mul_le_of_le_one_left (hti.2.2.1 21).le aux_sym_9572)

theorem of_nnreal_lem_319 {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : AuxStruct53 K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → auxDef_4947) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := nnrealDef_183 W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      aux_sym_2804 z₀ ^ 2 - aux_sym_2804 (ξ 0) ^ 2 + 2 * (aux_sym_2804 (ξ 0) ^ 2 - 𝔼 i, aux_sym_6129 (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      aux_sym_2804 z₀ ^ 2 + aux_sym_2804 (ξ 0) ^ 2 - 2 * aux_sym_6129 (g i • z₀) (ξ (ν i)) := fun i => by
    rw [aux_sym_6129, aux_eq_lem_14869 W.mass σ (ν i) 0, show aux_sym_2804 (g i • z₀) = aux_sym_2804 z₀ by
      rw [aux_sym_2804, aux_sym_2804, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, aux_sym_9332]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem dist_le_lem_96 (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → auxDef_4947} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (aux_sym_444 : aux_sym_7243 P → (A.res P).M.F) (c : Fin k → aux_sym_7243 P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : aux_sym_7243 P) ≠ c v) → dist (A.auxDef_6224 P (ξ x)) (aux_sym_444 x) ≤ δ) :
    dist (g P • A.auxDef_6224 P z₀) (A.auxDef_6224 P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (auxDef_10778 ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := aux_le_lem_709 (K := aux_sym_7243 P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (auxDef_10778 ℚ j))
  have hx : auxDef_10778 (aux_sym_7243 P) i' = auxDef_10778 (aux_sym_7243 P) i := by
    simp only [auxDef_10778]; push_cast [hi']; rw [CharP.cast_eq_zero (aux_sym_7243 P) (P : ℕ)]; ring
  have e₁ : dist (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i))) (aux_sym_444 (auxDef_10778 _ i)) ≤ δ := h _ hi
  have e₂ : dist (aux_sym_444 (auxDef_10778 _ i)) (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, auxDef_10778 (aux_sym_7243 P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← aux_eq_lem_8263, ← aux_eq_lem_8263]
  linarith [dist_triangle4 (A.auxDef_6224 P (g (i + 1) • z₀)) (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i)))
    (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i'))) (A.auxDef_6224 P (g (i' + 1) • z₀)),
    dist_triangle (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i))) (aux_sym_444 (auxDef_10778 _ i)) (A.auxDef_6224 P (ξ (auxDef_10778 ℚ i'))),
    aux_lem_20003 P (g (i + 1) • z₀) (ξ (auxDef_10778 ℚ i)),
    aux_lem_20003 P (ξ (auxDef_10778 ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (auxDef_10778 ℚ i')) (g (i' + 1) • z₀)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
