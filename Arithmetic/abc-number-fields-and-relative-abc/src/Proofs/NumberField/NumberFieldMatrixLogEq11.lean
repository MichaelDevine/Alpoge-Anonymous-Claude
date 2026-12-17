import Proofs.NumberField.NumberFieldRingHomZmod3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4341

section Over
variable {A₀ : aux_sym_279} {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem eq_of_matrix_lem_530 (π : Pair F) (t : Matrix κ ι ℤ) : (aux_sym_9362 (𝓞 F) t).map π.aux_sym_81 = aux_sym_9362 (aux_sym_7243 π.1) t := by
  ext i j
  simp [aux_sym_9362]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem eq_of_matrix_lem_939 (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 (𝓞 F) t) = aux_sym_9362 F t := by
  ext i j
  simp [aux_sym_9362, aux_sym_137]

theorem le_of_matrix_lem_184 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (aux_sym_9362 _ t) ≤ B.red π (S.map (aux_sym_9362 F t)) := by
  simpa only [eq_of_matrix_lem_530, eq_of_matrix_lem_939] using B.matrix_fld_2 π (aux_sym_9362 (𝓞 F) t) S

theorem aux_sym_8649 (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  aux_sym_3844.aux_eq_lem_8229 le_top (by rw [B.aux_sym_9838, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem aux_eq_lem_15505 (R : Type) [CommRing R] (f : κ → ι) : aux_sym_9362 R (matrixDef_26 ℤ f) = matrixDef_26 R f :=
  eq_of_ring_hom_lem_13 (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem matrix_eq_lem_125 (R : Type) [CommRing R] (f : κ → ι) :
    aux_sym_9362 R (matrixDef_26 ℤ f).transpose = (matrixDef_26 R f).transpose := by
  rw [← aux_eq_lem_15505 R]
  rfl

private theorem aux_eq_lem_5026 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (U : ι → M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 U = Finset.univ.inf fun j => (U j).aux_sym_254 (matrixDef_26 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open AuxStruct26.Sub in
theorem aux_eq_lem_7621 (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun j => B.red π (U j) := by
  classical
  rw [aux_eq_lem_5026, aux_eq_lem_5026]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem _ ι) fun j => ?_)
  · rw [← aux_eq_lem_15505]
    exact iff_of_matrix_lem_2.1 ((le_of_matrix_lem_184 B π (matrixDef_26 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (iff_of_matrix_lem_2.2 (aux_eq_lem_15505 F _ ▸ Finset.inf_le hj))))
  · rw [← matrix_eq_lem_125]
    exact (le_of_matrix_lem_184 B π (matrixDef_26 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (matrix_eq_lem_125 F _ ▸ matrix_finset_le_lem U j))

theorem aux_eq_lem_3181 {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (AuxNs6798.lam z R) = AuxNs6798.lam (fun v => B.auxDef_6224 π (z v)) R := by
  rw [AuxNs6798.lam, AuxNs6798.lam, aux_eq_lem_7621]
  rfl
end Over

variable (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_lem_29776 (e : ℕ) : A.B.AuxNs457 ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)) :=
  AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top _) (by
    rw [AuxNs6798.lam, aux_eq_lem_5026]
    exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem aux_lem_31652 (π : A.aux_sym_7730) (E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k) (h : E.AuxNs3959 π E') (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)).map
          (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))).map
          (aux_sym_9362 _ (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))))).toReal := by
  have hΓ := AuxNs6798.aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one e
  have h_step_55945 : E'.aux_decl_973 e = (A.B.red π (AuxNs6798.lam E.z E.R)).aux_sym_254 (aux_sym_9362 _ (AuxNs6798.co E.aux_sym_9587 E.R e)) := by
    rw [AuxNs6798.aux_eq_lem_5943 E' h.1 E.one, aux_eq_lem_3181, h.2.2, funext h.2.1]
  have g₁ := AuxNs6798.aux_eq_lem_15430 (aux_sym_9362 A.F (AuxNs6798.co E.aux_sym_9587 E.R e)) (AuxNs6798.lam E.z E.R)
  have g₂ := AuxNs6798.aux_eq_lem_15430 (aux_sym_9362 (aux_sym_7243 π.1) (AuxNs6798.co E.aux_sym_9587 E.R e))
    (A.B.red π (AuxNs6798.lam E.z E.R))
  unfold AuxNs6798.aux_sym_38 at g₁ g₂
  rw [← AuxNs6798.eq_of_matrix_lem_439] at g₁ g₂
  have below := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e)))
    ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))
  have above := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 (aux_sym_7243 π.1) (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).aux_sym_6126 (A.B.red π (AuxNs6798.lam E.z E.R)) := by
    rw [A.B.aux_sym_1430, aux_sym_8649]
  rw [aux_sym_3844.aux_eq_lem_7888 (le_of_matrix_lem_184 A.B π _ _), A.B.aux_sym_9838, hΓ, h_step_55945, ← g₁, ← g₂]
  rw [A.B.aux_sym_9838] at above
  rw [sum] at above
  rw [sum]
  linarith

end AuxNs4341

open AuxNs4341 in
theorem aux_lem_7774 : AuxNs4341 := by
  intro A k E P s E' e h
  have aux_sym_805 := fun τ (hτ : τ ∈ s) => aux_lem_31652 A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((aux_sym_805 τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.aux_sym_8319 P s (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))
    ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))
  rw [← AuxNs4244.matrixEnnrealNnrealDef_2] at bound
  have fin : A.B.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))
      ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e)) _ (aux_lem_29776 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl aux_sym_805, AuxStruct6.dim]
  exact real

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
