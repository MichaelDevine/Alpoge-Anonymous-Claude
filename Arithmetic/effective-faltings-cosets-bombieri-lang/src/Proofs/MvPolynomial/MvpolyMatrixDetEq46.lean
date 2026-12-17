import Proofs.MvPolynomial.MvpolyISupProd
import Proofs.MvPolynomial.MvpolyMatrixDet159

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module
open AuxNs3151.AuxNs963 (aux_sym_4174 mvpolyProdDef_5 auxDef_2944 of_mvpoly_lem_221 eq_of_mvpoly_matrix_lem_24)

namespace AuxNs3666

theorem eq_of_mvpoly_lem_91 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : coeffSumDef_11 v (C c * p) = v c * coeffSumDef_11 v p := by
  classical
  unfold coeffSumDef_11
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem eq_of_mvpoly_lem_229 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : mvpolyCoeffISupDef v (C c * p) = v c * mvpolyCoeffISupDef v p := by
  classical
  unfold mvpolyCoeffISupDef
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem card_prod_le_of_finset_lem_9 {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem le_of_mvpoly_finset_lem {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c h_step_19835 aux_sym_9652 : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ h_step_19835) (hl : ∀ p, f (l p) ≤ aux_sym_9652) :
    f (AuxNs3151.AuxNs963.mvpolyProdDef_5 ω l A B) * c ^ a ≤ h_step_19835 ^ a * aux_sym_9652 ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := card_prod_le_of_finset_lem_9 Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ aux_sym_9652 ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, aux_sym_9652 :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = aux_sym_9652 ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have h_step_27562 : 0 ≤ h_step_19835 ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold AuxNs3151.AuxNs963.mvpolyProdDef_5
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ h_step_19835 ^ a * aux_sym_9652 ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) h_step_27562

theorem aux_decl_119 {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (h_step_1311 : 0 ≤ V'') (aux_sym_7333 : 0 ≤ M)
    (aux_sym_5944 : 0 ≤ Z)
    (aux_sym_5406 : V'' ^ q = D ^ (N * R) * V ^ q) (h_step_1794 : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg h_step_1311 (pow_nonneg aux_sym_5944 _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg aux_sym_5944 _) h_step_1794 _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg aux_sym_5944 _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [aux_sym_5406, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg aux_sym_7333 _)

end AuxNs3666

theorem aux_lem_4396 : AuxNs3666 := by
  intro h_step_40869 h_step_27839 h_step_40274 h_step_41075 h_step_42618 h_step_38945 h_step_12427 h_step_19722 h_step_37946 h_step_33728 h_step_51424 h_step_49374 F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ aux_sym_10991 hq hτ hm hW hΛ h_step_54202 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have aux_sym_5944 : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have h_step_12012 : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at h_step_12012
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have h_step_34433 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, h_step_41736, aux_sym_6395⟩ := h_step_42618 F v τ q z y _ b hind hμ h_step_34433
  have aux_sym_7333 : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (AuxNs3151.matrixDetDef_6 z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at aux_sym_6395
  have h_step_1794 : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (aux_sym_5944 ▸ h_step_12012.le) _)]
      exact ciSup_le fun I => aux_sym_5944 ▸ h_step_38945 F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right aux_sym_6395 (pow_nonneg (aux_sym_5944 ▸ h_step_12012.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', h_step_23510⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have aux_sym_4595 : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := h_step_41736 j l
    subst h_step_23510
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have h_step_3685 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (aux_sym_4595 j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨h_step_46737, h_step_1859⟩ := h_step_40274 F ι τ Λ ρ s z q y G c b₀ h_step_54202 htan
  have h_step_25563 := (h_step_40274 F ι τ Λ ρ s z q y G c b h_step_54202 htan).1
  rw [← h_step_23510] at h_step_46737 h_step_1859 h_step_25563
  have h_step_3722 : ∀ i, C (z b) ^ (s.W + s.k) * aux_sym_6468 s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * aux_sym_6468 s z y'' b i := by
    intro i
    have h := congrArg (AuxNs3151.AuxNs963.subst G.transpose) (h_step_41075 F ι τ Λ ρ s z q y h_step_54202 htan b₀ b i)
    rw [h_step_46737 i, h_step_25563 i]
    simpa only [AuxNs3151.AuxNs963.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have h_step_2853 : Z = v (z b) := aux_sym_5944
  have h_step_1054 : 0 ≤ Z := aux_sym_5944 ▸ h_step_12012.le
  have aux_sym_3318 : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (aux_sym_6468 s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (aux_sym_6468 s z y'' b i) := by
    intro f hf i
    have h := congrArg f (h_step_3722 i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have h_step_36715 : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [h_step_2853]
    refine le_of_mul_le_mul_left ?_ (pow_pos h_step_12012 s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have h_step_1926 : ∀ i, coeffSumDef_11 v (aux_sym_6468 s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    h_step_36715 (aux_sym_3318 (coeffSumDef_11 v) (fun p hx => AuxNs3666.eq_of_mvpoly_lem_91 v hx p) i)
      (h_step_51424 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ aux_sym_4595).1
  have h_step_20371 : IsNonarchimedean v → ∀ i, mvpolyCoeffISupDef v (aux_sym_6468 s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    h_step_36715 (aux_sym_3318 (mvpolyCoeffISupDef v) (fun p hx => AuxNs3666.eq_of_mvpoly_lem_229 v hx p) i)
      ((h_step_51424 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ aux_sym_4595).2 hna)
  have h_step_34078 : ∀ p, coeffSumDef_11 v (aux_sym_4174 z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    h_step_2853 ▸ (h_step_49374 F v τ q z y'' b hmax h_step_3685 p).1
  have h_step_1789 : IsNonarchimedean v → ∀ p, mvpolyCoeffISupDef v (aux_sym_4174 z y'' p) ≤ Z ^ 2 := fun hna p =>
    h_step_2853 ▸ (h_step_49374 F v τ q z y'' b hmax h_step_3685 p).2 hna
  have h_step_55206 : ∀ k, (mvpolyProdDef_5 (aux_sym_6468 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).IsHomogeneous N :=
    fun k => of_mvpoly_lem_221 _ _ (h_step_40869 F τ Λ s z q y b₀) (h_step_27839 F τ q z y).1 _ _
  have he'' : (fun k => mvpolyProdDef_5 (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'') (aux_sym_10991 k).1 (aux_sym_10991 k).2) =
      fun k => AuxNs3151.AuxNs963.subst G.transpose
        (mvpolyProdDef_5 (aux_sym_6468 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2) := by
    funext k
    rw [← eq_of_mvpoly_matrix_lem_24]
    congr 1
    · funext x; exact h_step_46737 x
    · funext x; exact h_step_1859 x
  obtain ⟨hrank, hconj⟩ := h_step_12427 F q N
  have hV : v (matrixCoeffDef_6 fun k => mvpolyProdDef_5 (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'') (aux_sym_10991 k).1 (aux_sym_10991 k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ h_step_55206, map_mul, mul_pow, ← map_pow, h_step_19722 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (AuxNs3235 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (h_step_19835 aux_sym_9652 : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (matrixCoeffDef_6 fun k => mvpolyProdDef_5 (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'') (aux_sym_10991 k).1 (aux_sym_10991 k).2).det ≤
        ∏ k, f (mvpolyProdDef_5 (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'') (aux_sym_10991 k).1 (aux_sym_10991 k).2) →
      (∀ i, f (aux_sym_6468 s z y'' b₀ i) * Z ^ s.k ≤ h_step_19835) → (∀ p, f (aux_sym_4174 z y'' p) ≤ aux_sym_9652) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (h_step_19835 ^ a * aux_sym_9652 ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f h_step_19835 aux_sym_9652 aux_sym_706 hmul h_step_7840 hω hl
    have hfac := fun k => AuxNs3666.le_of_mvpoly_finset_lem f aux_sym_706 hmul (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'')
      (aux_sym_10991 k).1 (aux_sym_10991 k).2 (pow_nonneg h_step_1054 s.k) hω hl
    have aux_sym_3246 := AuxNs3666.card_prod_le_of_finset_lem_9 Finset.univ _ (fun k => aux_sym_706 _)
      (pow_nonneg (pow_nonneg h_step_1054 s.k) a) hfac
    rw [hcard] at aux_sym_3246
    have hB : v (matrixCoeffDef_6 fun k => mvpolyProdDef_5 (aux_sym_6468 s z y'' b₀) (aux_sym_4174 z y'') (aux_sym_10991 k).1 (aux_sym_10991 k).2).det *
        Z ^ (s.k * a * R) ≤ (h_step_19835 ^ a * aux_sym_9652 ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right h_step_7840 (pow_nonneg (pow_nonneg (pow_nonneg h_step_1054 _) _) _)).trans aux_sym_3246
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact AuxNs3666.aux_decl_119 q (s.k * a) N R (v.nonneg _) (v.nonneg _) aux_sym_7333 h_step_1054 hV h_step_1794 hB
  have h_step_1239 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coeffSumDef_11 v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have h_step_25019 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ mvpolyCoeffISupDef v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (coeffSumDef_11 v) _ _ h_step_1239 (fun β t g => (h_step_33728 F v (Fin q) β t g).1) (h_step_37946 F v q N _).1
      h_step_1926 h_step_34078).trans (le_of_eq ?_), fun hna => (hbound (mvpolyCoeffISupDef v) _ _ h_step_25019
      (fun β t g => (h_step_33728 F v (Fin q) β t g).2 hna) ((h_step_37946 F v q N _).2 hna) (h_step_20371 hna) (h_step_1789 hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
