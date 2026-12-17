module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_5167.V.aux_sym_7037

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem aux_lem_2782 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    AuxNs4904 (G^[j] g) x :=
  hx.mono (hG.aux_sym_3857 hij le_rfl)

private theorem aux_lem_32735 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x)
    (hy : AuxNs4904 (G^[i] g) y) : AuxNs4904 (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.aux_sym_351 le_rfl le_rfl)

private theorem aux_lem_5965 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x) :
    AuxNs4904 (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact aux_lem_32735 hG hx hx

private theorem aux_lem_8212 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x)
    (hy : AuxNs4904 (G^[i] g) y) : AuxNs4904 (G^[i + 1] g) (x / y) :=
  (hx.aux_decl_448 hy).mono (hG.aux_sym_351 le_rfl le_rfl)

private theorem aux_lem_23004 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x)
    (hy : AuxNs4904 (G^[i] g) y) : AuxNs4904 (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.aux_sym_266 (hG.aux_sym_351 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.aux_sym_351 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem aux_lem_1346 (hG : aux_sym_8606 G) (hx : AuxNs4904 (G^[i] g) x)
    (hy : AuxNs4904 (G^[i] g) y) : AuxNs4904 (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact aux_lem_23004 hG hx hy.aux_sym_191

private theorem aux_lem_20804 (hG : aux_sym_8606 G) {n : ℕ} (hn : n ≤ 999) :
    AuxNs4904 (G^[2] g) n :=
  (AuxNs4904.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.aux_le_lem_4309 g))

private theorem dist_lem (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem dist_of_complex_lem_3 (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [dist_lem]
  ring

theorem aux_lem_29387 : auxDef_2934 := by
  rintro G G' hGG' g u₀ u₁ z o aux_sym_8036 ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, h_step_12493⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact aux_sym_8036 (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := dist_of_complex_lem_3 u₀ u₁ z o
    rw [hde, hda, hdc, hdb, h_step_12493, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : AuxNs4904 g x) : AuxNs4904 (G^[1] g) (x ^ 2) :=
    aux_lem_5965 (i := 0) hG hx
  have aux_sym_1810 : AuxNs4904 (G^[5] g) A :=
    aux_lem_1346 hG (aux_lem_23004 hG (hsq ha) (hsq he))
      (aux_lem_2782 hG (hsq hc) (by norm_num))
  have aux_sym_4132 : AuxNs4904 (G^[5] g) B :=
    aux_lem_1346 hG (aux_lem_23004 hG (hsq hb) (hsq he))
      (aux_lem_2782 hG (hsq hd) (by norm_num))
  have h4 : AuxNs4904 (G^[5] g) 4 :=
    aux_lem_2782 hG (aux_lem_20804 (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : AuxNs4904 g x) (hX : AuxNs4904 (G^[5] g) X) :
      AuxNs4904 (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact aux_lem_1346 hG (aux_lem_32735 hG h4
      (aux_lem_2782 hG (aux_lem_32735 hG (hsq hx) (hsq he)) (by norm_num))) (aux_lem_5965 hG hX)
  have h_step_55544 : AuxNs4904 (G^[9] g) Q := by
    refine AuxNs4904.aux_lem_29694 ?_
    rw [hQP, hP]
    exact aux_lem_32735 hG (hfac ha aux_sym_1810) (hfac hb aux_sym_4132)
  have hnum : AuxNs4904 (G^[11] g) (A * B + Q) :=
    aux_lem_23004 hG (aux_lem_2782 hG (aux_lem_32735 hG aux_sym_1810 aux_sym_4132) (by norm_num)) h_step_55544
  have hden : AuxNs4904 (G^[11] g) (2 * e ^ 2) := by
    refine aux_lem_2782 hG (aux_lem_32735 hG (aux_lem_20804 (n := 2) hG (by norm_num))
      (aux_lem_2782 hG (hsq he) (by norm_num))) (by norm_num)
  have h_step_48225 : AuxNs4904 (G^[14] g) t := by
    refine AuxNs4904.aux_lem_29694 ?_
    rw [ht]
    exact aux_lem_1346 hG (aux_lem_2782 hG (aux_lem_23004 hG (hsq ha) (hsq hb)) (by norm_num))
      (aux_lem_8212 hG hnum hden)
  exact ⟨t, h_step_48225.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end AuxNs3019.AuxNs1893
