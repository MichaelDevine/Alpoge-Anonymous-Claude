import Proofs.WittVector.WittNumberFieldPlace19
import Proofs.WittVector.WittNumberFieldMvpoly54
import Proofs.WittVector.WittNumberFieldMvpolyEq6
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial _root_.NumberField aux_sym_5167

def aux_decl_534 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * aux_decl_965 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem aux_lem_29363 {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → wittNumberFieldMvpolyDef_16 d (AuxNs4022 N q d (aux_decl_916 N t)) (auxDef_11688 N q d (aux_decl_916 N t))
      (aux_sym_10064 N q t + 1) (d + 1) (5 * aux_decl_965 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : auxDef_13341) (hP : mvpolyMatrixCardDef_5) (hD : numberFieldMatrixLogDef) (hF : numberFieldPlaceMatrixDef_4 cF) (hA : wittMatrixDetDef_12) :
    numberFieldPlaceMatrixDef_23 fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd aux_sym_1872 hB T h_step_14247 aux_sym_5389 y hy c a J hc aux_sym_446 aux_sym_10077 aux_sym_2090 aux_sym_5417 h_step_20549 aux_sym_2965 h_step_26621 hvol aux_sym_5952
      ξ hξ h_step_32370
  by_contra hcon
  push_neg at hcon
  have aux_sym_1538 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨aux_sym_10160, hcR, hdk, aux_sym_1068, hgk, aux_sym_8921⟩ := hP N q d t u hN aux_sym_1538
  obtain ⟨hD0, hD1⟩ := hD F q N aux_sym_1872
  have aux_sym_6142 : 0 < aux_decl_965 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * matrixLogDef_2 aux_sym_1872 := ⟨_, rfl⟩
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have h_step_23650 : (1 : ℝ) ≤ matrixLogDef_2 aux_sym_1872 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixLogDef_2 aux_sym_1872 ≤ J := by
    simp only [← hQ] at aux_sym_5952
    push_cast at aux_sym_5952
    exact aux_sym_5952
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixLogDef_2 aux_sym_1872 =
      Q * o + Q * matrixLogDef_2 aux_sym_1872 + o + matrixLogDef_2 aux_sym_1872 := by rw [ho]; ring
  have h_step_6475 : 0 ≤ o := by rw [ho]; positivity
  have h_step_14648 : (Q : ℝ) ≤ Q * matrixLogDef_2 aux_sym_1872 := le_mul_of_one_le_right h_step_17208 h_step_23650
  have aux_sym_10487 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * matrixLogDef_2 aux_sym_1872 := mul_le_mul_of_nonneg_left
      hD1 h_step_17208
  have hsum : (Q : ℝ) * o + Q * matrixLogDef_2 aux_sym_1872 + o + matrixLogDef_2 aux_sym_1872 ≤ J := e1 ▸ hJ'
  have h_step_11873 : 0 ≤ (Q : ℝ) * matrixLogDef_2 aux_sym_1872 := mul_nonneg h_step_17208 (by linarith only [h_step_23650])
  have h_step_15574 : 0 ≤ (Q : ℝ) * o := mul_nonneg h_step_17208 h_step_6475
  have h_step_3913 : (Q : ℝ) * o ≤ J := by linarith only [hsum, h_step_11873, h_step_6475, h_step_23650]
  have h_step_23533 : (Q : ℝ) ≤ J := by linarith only [hsum, h_step_14648, h_step_15574, h_step_6475, h_step_23650]
  have h_step_12722 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, aux_sym_10487, h_step_15574, h_step_6475, h_step_23650]
  have h_step_97 : o ≤ J := by linarith only [hsum, h_step_15574, h_step_11873, h_step_23650]
  obtain ⟨z, h_step_30785, M, M₀, aux_sym_4775, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd aux_sym_1872 hB T h_step_14247 aux_sym_5389 y hy c a J hc aux_sym_446 aux_sym_10077 aux_sym_2090 aux_sym_5417 h_step_20549 aux_sym_2965 h_step_26621 hvol (ho ▸
        h_step_97) ξ hξ h_step_32370 hcon
  rw [← ho] at fd
  have aux_sym_8237 := hO N q d t u hN aux_sym_1538
  rw [← hQ] at aux_sym_8237
  obtain ⟨p, hp, σ, h_step_41104, hkp, hσ, h_step_12634⟩ := hW d (AuxNs4022 N q d (aux_decl_916 N t)) (auxDef_11688 N q d (aux_decl_916 N
      t)) (aux_sym_10064 N q t + 1) (d + 1) (aux_decl_965 N q d t u) Q Q
    aux_sym_6142 aux_sym_8237 F hd J z (mvpolyMatrixDef_10 N q d t (𝓞 F) aux_sym_1872 h_step_30785 M M₀ aux_sym_4775 j₁ j₂) auxDef_3843 (auxDef_11008 N q d t u)
    (sumDef_52 N q d t c' h') (aux_sym_3734 N q d t u h') (matrixDetNormDef z aux_sym_1872 M M₀) h_step_23533 h_step_12722 (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨aux_sym_8921 _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h_step_17208).trans h_step_3913, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.aux_sym_734 j (by omega)).1, (fd.aux_sym_734 j (by omega)).2.1,
      (fd.aux_sym_734 j (by omega)).2.2⟩) fd.ne fd.small
  have aux_sym_1133 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ matrixDetNormDef z aux_sym_1872 M M₀) → False := fun h1 h2 => h_step_41104 (h1.trans h2)
  have h_step_38682 : ¬ (p : ℤ) ∣ M := fun h => aux_sym_1133 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have h_step_16386 : ¬ (p : ℤ) ∣ M₀ := fun h => aux_sym_1133 h ((dvd_mul_left _ _).mul_right _)
  have aux_sym_6395 : ∀ i f, (σ i (aux_sym_1872 f).det).coeff 0 ≠ 0 := fun i f =>
    aux_sym_349.coeff_ne_zero_lem (hσ (aux_sym_1872 f).det) (fun h => aux_sym_1133 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN aux_sym_1538 p hkp (𝓞 F) σ aux_sym_1872 h_step_30785 M M₀ aux_sym_4775 j₁ j₂ fd.aux_sym_9365 fd.aux_sym_9316 h_step_38682
      h_step_16386 aux_sym_6395
    c' h' fd.aux_sym_3044 fd.hb
  have hz := h_step_12634 _ hmem
  have up := aux_sym_349.coeff_ne_zero_lem (hσ (z AuxNs4022.aux_sym_18)) (fun h => aux_sym_1133 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have aux_sym_10248 := aux_sym_349.coeff_ne_zero_lem (hσ (z AuxNs4022.g)) (fun h => aux_sym_1133 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have aux_sym_10152 := aux_sym_349.coeff_ne_zero_lem (hσ (z AuxNs4022.aux_sym_135)) (fun h => aux_sym_1133 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, aux_sym_349.coeff_eq_lem_109] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (aux_sym_10248 i)))) (pow_ne_zero _ (pow_ne_zero _ (aux_sym_10152 i)))) hz

theorem aux_lem_24299 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : cardDef_54 B)
    (hW : auxDef_13341) (hP : mvpolyMatrixCardDef_5) (hD : numberFieldMatrixLogDef) (hF : numberFieldPlaceMatrixDef_4 cF) (hA : wittMatrixDetDef_12) :
    numberFieldPlaceMatrixDef_23 (aux_decl_534 B cF) := by
  refine aux_lem_29363 (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : aux_decl_965 N q d t u ≤ 5 * aux_decl_965 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem aux_lem_7628 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : cardDef_54 B) (hW : auxDef_13341)
    (hP : mvpolyMatrixCardDef_5) (hD : numberFieldMatrixLogDef) (hF : numberFieldPlaceMatrixDef_4 cF) (hA : wittMatrixDetDef_12) (hR : auxDef_4555) :
    numberFieldPlaceMatrixDef_2 (aux_decl_882 (aux_decl_534 B cF)) :=
  hR _ (aux_lem_24299 hO hW hP hD hF hA)

theorem aux_lem_21883 {B aux_sym_10515 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : cardDef_25 B) (hO :
    cardDef_132 aux_sym_10515)
    (aux_sym_8237 : auxDef_13271) (hW : auxDef_13341) (hP : mvpolyMatrixCardDef_5) (hD : numberFieldMatrixLogDef) (hF : numberFieldPlaceMatrixDef_4 cF)
    (hA : wittMatrixDetDef_12) (hR : auxDef_4555) : numberFieldPlaceMatrixDef_2 (aux_decl_882 (aux_decl_534 (aux_decl_962 B aux_sym_10515) cF)) :=
  aux_lem_7628 (aux_sym_8237 B aux_sym_10515 hB hO) hW hP hD hF hA hR

end aux_sym_4781.AuxNs4098
