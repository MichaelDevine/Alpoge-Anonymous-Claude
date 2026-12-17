import Proofs.Complex.PrimeComplex3
import Proofs.Matrix.MatrixFinrankSubmoduleIff3
import Proofs.Matrix.MatrixLinearMapAlgHomIff2
import Proofs.Matrix.MatrixTraceRingHom4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B Module
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940)
open AuxStruct26 in
theorem aux_decl_445 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) {D D' : AuxStruct54} {T : AuxNs3698 D} {T' : AuxNs3698 D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : aux_sym_3505 D D' U α y y₁) (m : T.AuxNs1714 σ y y u) (m' : T'.AuxNs1714 σ y₁ y₁ v) : matrixDef_261 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, aux_sym_8244⟩ := aux_sym_2096 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => aux_sym_3452 e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => aux_sym_6933⟩
  have c := aux_sym_6501.of_ring_hom_complex_lem_28 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 co mp (((aux_sym_8244 U α G g).2.2 y y₁).2 r)
  rw [aux_iff_lem_713 (P.wf _ _ _ _ mp).2.2.2.1, aux_eq_lem_7893] at c
  refine (aux_iff_lem_1450 w.c w'.c).2 fun z a => And.right (a := aux_sym_41 u *ᵥ z ∈ aux_sym_10903 U) ?_
  rw [← aux_iff_lem_1654 g, ← aux_eq_lem_9546]
  exact c _ ((aux_iff_lem_1654 g).2 ⟨a, rfl⟩)

theorem aux_lem_10085 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (sp : linearMapDef_113) (aux_sym_10448 : auxDef_5028) (aux_sym_6886 : aux_sym_4958) : aux_sym_4958.auxDef_11765 := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, aux_sym_1252, aux_sym_8663, r, aux_sym_1726, aux_sym_9842⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  obtain ⟨T, t, ex⟩ := aux_sym_10448 g E _ π s
  obtain ⟨w, aux_sym_4542, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (aux_sym_74 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, aux_sym_74 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.aux_eq_lem_4432 (aux_sym_8663 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ aux_sym_4713 U, aux_sym_74 ℝ b (aux_sym_4062 α *ᵥ z) = r z := fun z => aux_eq_lem_9865 (f := aux_sym_74 ℝ b ∘ₗ (aux_sym_4062 α).mulVecLin) fun x p => by
    rw [aux_sym_1726, ← e x p, aux_sym_8403, eq_of_matrix_lem_167]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := aux_decl_445 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 (α := α) (aux_sym_6886 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.aux_sym_9417 (by rw [h.aux_sym_1028, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (aux_sym_8663 x p).2 x' p']),
      h.aux_sym_9417 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : aux_sym_8218 x ∈ aux_sym_4713 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← aux_sym_9842 _ o, h.aux_sym_1028, eq_of_matrix_lem_167, e' _ o, h.aux_sym_822 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m aux_sym_4542
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine aux_sym_9078.aux_sym_918.aux_sym_10467 (a N o (A₀ *ᵥ x) A _ (by rw [hA, eq_of_matrix_lem_219 eA, map_smul, e _ p]) (aux_eq_lem_10359 _))
      (aux_sym_9078.aux_sym_918.aux_sym_10034 ?_ (aux_sym_9078.aux_sym_918.aux_sym_7878 _ _))
    obtain rfl : B = aux_sym_74 ℤ b (B₀ *ᵥ x') := aux_sym_5009 (by rw [hB, aux_eq_lem_10359, eq_of_matrix_lem_219 eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.aux_sym_6375 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, aux_eq_lem_14167, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end aux_sym_6671.aux_sym_2902.AuxNs2056
