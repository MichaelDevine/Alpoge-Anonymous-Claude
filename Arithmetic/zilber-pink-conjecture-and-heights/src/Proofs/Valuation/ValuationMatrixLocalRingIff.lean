import Proofs.Valuation.ValuationMatrixAlgHom

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10109 aux_sym_10798 AuxNs369)
variable {g r : ℕ}

lemma zmod_iff_lem_20 {G N : ℕ} {A B : AuxNs196 G ℤ} : AuxNs1940 N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma aux_eq_lem_6286 {G N : ℕ} {a : AuxNs196 G ℤ} (h : AuxNs1940 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : AuxStruct24 G) :
    ∃ n, aux_sym_251 (a *ᵥ x) (a *ᵥ y) = aux_sym_251 x y + N * n := by
  obtain ⟨C, hC⟩ := aux_sym_4059.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [aux_sym_251, aux_sym_251, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma aux_exists_lem_544 {G N : ℕ} {a : AuxNs196 G ℤ} (h : AuxNs1940 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', AuxNs1940 N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [zmod_iff_lem_20, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, zmod_iff_lem_20.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma aux_lem_27235 (a : AuxNs196 (g + r) ℤ) (c : AuxStruct24 g) : pp (a *ᵥ aux_decl_220 c) = aux_sym_8626 a *ᵥ c := by
  ext i
  change ∑ j, a (aux_sym_7858 g r (.inl i)) j * aux_decl_220 c j = ∑ j, aux_sym_8626 a i j * c j
  rw [← (aux_sym_7858 g r).sum_comp, Fintype.sum_sum_type]
  simp only [aux_decl_220, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma aux_lem_22942 {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : AuxNs196 (g + r) ℤ}
lemma aux_eq_lem_1607 (h : AuxNs51 L a) (x : AuxStruct24 (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma aux_lem_2368 (h : AuxNs51 L a) (j : Fin r) (i : aux_sym_6975 (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := aux_exists_lem_544 h.2.1
  obtain ⟨C, hC⟩ := aux_sym_4059.1 ha
  refine aux_lem_24424 (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := aux_eq_lem_6286 h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : aux_sym_251 (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = aux_sym_251 (a' *ᵥ z) (low ℤ g j) := by
    simp only [aux_sym_1297, aux_eq_lem_1607 h, aux_lem_12510, aux_eq_zero_lem_1694, aux_eq_zero_lem_278, dotProduct_zero]
  rw [e, aux_eq_lem_3595, aux_eq_lem_13305, hn, t, aux_eq_lem_6916, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma aux_lem_8891 (h : AuxNs51 L a) (x : AuxStruct24 (g + r)) (i : aux_sym_6975 g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (aux_sym_7858 g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((aux_lem_2368 h j (aux_sym_7858 g r (.inl i))).trans (dvd_of_eq ?_))
    simp [aux_eq_lem_3063]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma aux_iff_lem_2078 {x : AuxStruct24 (g + r)} : aux_sym_8115 L x ↔ ∃ (o : aux_sym_6554 r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • aux_sym_6534 o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← aux_eq_lem_12499] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, aux_sym_8790 g (μ • aux_sym_6534 o) (.inr (Fin.natAdd g j)) = μ * aux_sym_6534 o j := fun j => congrFun (aux_eq_lem_13966 (g := g) (μ • aux_sym_6534 o)) j
    exact ⟨aux_sym_8790 g (μ • aux_sym_6534 o), ⟨o, μ, h1, fun j => by rw [e, ← aux_eq_lem_12499]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma aux_lem_13282 {x y : AuxStruct24 (g + r)} (h : aux_sym_8115 L x) (e : wt y = wt x) : aux_sym_8115 L y := aux_iff_lem_2078.2 (e ▸ aux_iff_lem_2078.1 h)
lemma aux_lem_11332 {x : AuxStruct24 (g + r)} (e : wt x = 0) : aux_sym_8115 L x := aux_iff_lem_2078.2 ⟨none, 0, by simp, by simp [e]⟩
lemma aux_eq_lem_1201 {F : Type} [Field F] {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F} (S : aux_sym_10453 (2 * L) ζ u) (h : AuxNs51 L a) (y : AuxStruct24 (g + r))
    (c : AuxStruct24 g) : u (a *ᵥ (aux_decl_220 ((L : ℤ) • c) + y)) = ζ (aux_sym_251 (aux_decl_220 ((L : ℤ) • c)) y) * aux_sym_3730 ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := aux_sym_4059.1 h.1
  obtain ⟨n, hn⟩ := aux_eq_lem_6286 h.2.1 (aux_decl_220 ((L : ℤ) • c)) y
  have p : pp (a *ᵥ aux_decl_220 ((L : ℤ) • c) - aux_decl_220 ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, aux_lem_27235, aux_eq_lem_9220, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.aux_sym_110 (aux_decl_220 ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, aux_eq_lem_1607 h, sub_self])
  rw [aux_eq_lem_2747, aux_eq_lem_12269, p, aux_eq_lem_3595, hn] at this
  rw [mulVec_add, aux_sym_3730, ← mul_assoc, ← S.pure.aux_sym_7340, aux_eq_lem_10861 (aux_decl_220 _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine aux_eq_lem_14873 S.pure (aux_sym_251 (C *ᵥ c) c + n) ?_
  rw [aux_eq_lem_6916, aux_eq_lem_6916, aux_eq_lem_12349]; push_cast; ring
end

theorem aux_lem_26890 (H : auxDef_1105) : complexDef_72 := by
  intro g r M L c₀ hM hL T hT κ O a b v1 h_step_14509 G ha hb e
  obtain ⟨h_step_51333, aux_sym_5601⟩ := aux_sym_6978 O.valuation (aux_sym_7145 _ M) (aux_sym_7145 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have aux_sym_5270 : k ≠ 0 := by rintro rfl; simp [hk] at h_step_51333
  have h_step_43083 : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (aux_sym_6978 O.valuation (by simpa using aux_sym_7145 O.valuation 2) (aux_sym_7145 _ (2 * k)) (by
    rw [← h_step_51333, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := aux_lem_32302 H h_step_43083 hT (ne_zero_of_complex_lem_87 G)
  have ga := le_of_complex_lem_18 H hT hk aux_sym_5270 v2 G h_step_43083
  have hP := aux_lem_6420 h_step_43083
  generalize aux_sym_2578 L c₀ T = u at e S ga ⊢
  generalize aux_sym_10798 (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := aux_eq_lem_8904 v S.pure (by omega)
  have aux_sym_9065 : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have aux_sym_10046 : IsCoprime (L : ℤ) 4 := by simpa using aux_sym_9065.pow_right (n := 2)
  have h_step_19698 : IsCoprime (L : ℤ) 16 := by simpa using aux_sym_9065.pow_right (n := 4)
  have aux_sym_6643 : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, aux_eq_lem_1607 ha, aux_eq_lem_1607 hb, sub_self]
  have s1 : ∀ x, aux_sym_8115 L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : AuxStruct24 (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : aux_sym_10453 (2 * L) ζ' u' := aux_sym_10453.aux_sym_254 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine aux_lem_27807 L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (aux_sym_6643 x) (κ := ρ ⟨κ, h_step_14509.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((aux_lem_1295 v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((aux_lem_1295 v _).1 this).ne v2
    · refine aux_eq_lem_4209 v aux_sym_5601 ?_ ((aux_lem_1295 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← aux_eq_lem_6015 S.pure, ← aux_eq_lem_8996 S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (aux_lem_5595 S''.pure (aux_sym_251 (aux_decl_220 ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← aux_eq_lem_1201 S'' ha, ← aux_eq_lem_1201 S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (aux_lem_1295 v _).2 (e _ (aux_lem_13282 hx (by simp)))
  have s2 : ∀ x, aux_sym_8115 L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => aux_lem_22942 fun i =>
    h_step_19698.symm.mul_dvd (by
      have := dvd_sub (aux_lem_8891 ha x i) (aux_lem_8891 hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have aux_sym_7098 : ∀ x, aux_sym_8115 L x → u (a *ᵥ x) = ζ (aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.aux_sym_110 (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (aux_sym_6643 x), add_sub_cancel]
  have aux_sym_4960 : ∀ x y, ∃ n : ℤ, aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = aux_sym_251 (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      aux_sym_251 (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := aux_eq_lem_6286 ha.2.1 x y
    obtain ⟨n', hn'⟩ := aux_eq_lem_6286 hb.2.1 x y
    have t := aux_sym_1297 (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [aux_sym_6643, aux_sym_6643, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [aux_eq_lem_3595, aux_eq_lem_13305, aux_eq_lem_10861 (b *ᵥ x) (a *ᵥ y), aux_eq_lem_10861 (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = aux_sym_251 (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [aux_sym_1297, aux_sym_6643, aux_eq_lem_1607 hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have aux_sym_9858 : ∀ x, aux_sym_8115 L x → v (ζ (aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : aux_sym_8115 L (x + (2 * L : ℤ) • aux_decl_220 m) := aux_lem_13282 hx (by rw [map_add, map_smul, aux_eq_zero_lem_1434, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := aux_lem_22942 (aux_lem_8891 hb (aux_decl_220 m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • aux_decl_220 m))) = 1 := by
      have := S.aux_sym_110 (b *ᵥ x + (2 * L : ℤ) • aux_decl_220 m) (d := (2 * L : ℤ) • (b *ᵥ aux_decl_220 m - aux_decl_220 m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, aux_eq_lem_1607 hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ aux_decl_220 m =
        b *ᵥ x + (2 * L : ℤ) • aux_decl_220 m + (2 * L : ℤ) • (b *ᵥ aux_decl_220 m - aux_decl_220 m) by module, this, map_mul, z, hm, one_mul]
    rw [aux_sym_7098 _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨aux_sym_6544, h2⟩ := s2 (aux_decl_220 m) (aux_lem_11332 (aux_eq_zero_lem_1434 m))
    obtain ⟨aux_sym_1186, h3⟩ := aux_sym_4960 (aux_decl_220 m) x
    have p1 := pr x (aux_decl_220 m) (aux_eq_zero_lem_1434 m)
    have p2 := pr (aux_decl_220 m) (aux_decl_220 m) (aux_eq_zero_lem_1434 m)
    rw [h1, aux_eq_lem_6916] at p1
    rw [h2, aux_eq_lem_6916] at p2
    rw [p1, h1, h2, aux_eq_lem_6916, aux_eq_lem_12349] at h3
    rwa [aux_eq_lem_14873 S.pure (b := aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * aux_sym_251 n1 (pp (b *ᵥ aux_decl_220 m)) - 16 * L * aux_sym_251 aux_sym_6544 n1 + 2 * L * aux_sym_1186 +
      2 * L * aux_sym_251 aux_sym_6544 (pp (b *ᵥ aux_decl_220 m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • aux_decl_220 m) - b *ᵥ (x + (2 * L : ℤ) • aux_decl_220 m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ aux_decl_220 m - b *ᵥ aux_decl_220 m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_6916, aux_eq_lem_12349, p1, p2, h3]; ring)] at this
  have h_step_29649 : v (κ - 1) < 1 := by
    have := aux_sym_9858 0 (aux_lem_11332 (map_zero _))
    rwa [mulVec_zero (A := b), aux_eq_zero_lem_278, S.pure.z0, Valuation.map_sub_swap] at this
  have aux_sym_4813 : ∀ x, aux_sym_8115 L x → ζ (aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    aux_eq_lem_4209 v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, aux_sym_5601])
      (by rw [← aux_eq_lem_6015 S.pure, ← aux_eq_lem_8996 S.pure (aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (aux_sym_9858 x hx) h_step_29649)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [aux_eq_lem_4209 v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn h_step_29649, aux_sym_7098 x hx, aux_sym_4813 x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = aux_sym_6534 o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => aux_lem_22942 fun i => by
    have := s1 ((4 : ℤ) • x) (aux_iff_lem_2078.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact aux_sym_10046.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = aux_sym_6534 o → (L : ℤ) ∣ aux_sym_251 (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := aux_sym_4813 ((4 : ℤ) • x) (aux_iff_lem_2078.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, aux_eq_lem_6916, aux_eq_lem_12349] at this
    rw [← aux_lem_1546 S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : aux_sym_6975 (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = aux_sym_7858 g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (aux_sym_7858 g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : AuxStruct24 (g + r)) = aux_sym_6534 o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := aux_eq_lem_10087 j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (aux_sym_7858 g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (aux_sym_6643 _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := aux_eq_lem_10087 j
  have aux_sym_10634 : wt (aux_sym_8790 g (aux_sym_6534 o')) = aux_sym_6534 o' := aux_eq_lem_13966 _
  have lo : (L : ℤ) ∣ aux_sym_251 (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ aux_sym_8790 g (aux_sym_6534 o')) := by
    by_cases c : wt (Pi.single p 1 : AuxStruct24 (g + r)) = aux_sym_6534 o'
    · have := t2 o' _ c
      rw [aux_sym_1297, aux_sym_6643, aux_eq_lem_1607 hb, hn, aux_eq_lem_6916, zero_dotProduct] at this ⊢
      rw [c] at this; rw [aux_sym_10634]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨h_step_39265, h''⟩ : ∃ h_step_39265, wt (Pi.single p 1 + aux_sym_8790 g (aux_sym_6534 o')) = aux_sym_6534 h_step_39265 := by
      rw [map_add, aux_sym_10634]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := aux_eq_lem_4948 (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨aux_sym_1323, h1⟩ := t2 _ _ h''
    obtain ⟨aux_sym_1492, h2⟩ := t2 _ _ ho
    obtain ⟨aux_sym_4257, h3⟩ := t2 _ _ aux_sym_10634
    obtain ⟨aux_sym_9620, h4⟩ := aux_sym_4960 (aux_sym_8790 g (aux_sym_6534 o')) (Pi.single p 1)
    rw [hn, aux_eq_lem_12349] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_2747, h2, h3, h4] at h1
    exact aux_sym_9065.dvd_of_dvd_mul_left ⟨aux_sym_1323 - aux_sym_1492 - aux_sym_4257 + aux_sym_251 (pp (a *ᵥ aux_sym_8790 g (aux_sym_6534 o') - b *ᵥ aux_sym_8790 g (aux_sym_6534 o'))) n - 32 * L * aux_sym_9620,
      by linear_combination h1⟩
  rw [aux_sym_1297, aux_sym_6643, aux_eq_lem_1607 hb, hn, aux_eq_lem_6916, zero_dotProduct, aux_sym_10634, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end aux_sym_2832.aux_sym_6397
