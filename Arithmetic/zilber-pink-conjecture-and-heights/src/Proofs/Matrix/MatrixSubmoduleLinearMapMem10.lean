import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixTraceComplex3
import Proofs.Complex.ComplexMod20
import Proofs.Matrix.MatrixDetFinrankEq24
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4
import Proofs.MvPolynomial.MvpolyMatrixComplex64

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix Complex aux_sym_6671 Set
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_5458)
open aux_sym_2832 (aux_sym_10858)

theorem aux_mem_lem_988 (g r : ℕ) : I • (1 : aux_sym_3628 (g + r)) ∈ aux_sym_10858 g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : aux_sym_3628 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : aux_sym_3628 g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : aux_sym_3628 g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem aux_lem_30891 (a : AuxStruct182) {n g r : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} (p : aux_sym_5800 𝔲 D ρ)
    {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : ∃ μ, aux_sym_6738 ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (aux_sym_332 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.aux_sym_4391 A).1 ((q A).1 m)
    exact ⟨_, MatrixDetNs37.complex_eq_of_linear_map_lem_5 ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem of_subgroup_complex_lem_15 {n : ℕ} (D : aux_sym_2482 n) (Γ : Subgroup (aux_sym_5527 n)) (μ : aux_sym_3583 n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.aux_eq_zero_lem_1359, add_zero, mul_one, show (1 : aux_sym_5527 n).1.map (Int.cast : ℤ → ℂ) = 1 from L.aux_eq_lem_9070, one_mulVec]⟩

theorem aux_sym_7086 (a : AuxStruct182) (aux_sym_10990 : auxDef_8773) (aux_sym_10091 : aux_sym_8415) (pt : auxDef_2992) (aux_sym_4329 : auxDef_12049) (fr : auxDef_12162) (c1 : AuxNs335) (c2 : aux_sym_2246) (aux_sym_2835 : auxDef_8563) (aux_sym_6886 : auxDef_8653) :
    auxDef_13342 := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.fld_134 g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := aux_sym_10990 g r 𝔲 𝒟.symm
  choose! ε hε using fun T => aux_lem_30891 a p (T := T)
  have u1 : ∀ {T μ}, aux_sym_6738 ρ T μ → ε T = μ := fun h => (aux_sym_10091 n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have aux_sym_8753 : ∀ {T T' μ}, aux_sym_6738 ρ T μ → aux_sym_6738 ρ T' μ → T = T' := fun h h' =>
    aux_sym_2832.aux_sym_1764.aux_lem_13777 (a.l.aux_sym_8447 g r _ h.1).1 (a.l.aux_sym_8447 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (aux_mem_lem_988 g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := aux_sym_4329 n g r 𝔲 D ρ _ _ p h₀ (aux_sym_2832.aux_sym_5353 g r M) (fun β h => ((aux_sym_9404.mem β).1 h).1)
    (aux_sym_9404.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := aux_sym_2835 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace aux_sym_6886 := (aux_sym_6886 n D μ₀ p0 Γ ar).1
  have aux_sym_5355 : ∀ T ∈ aux_sym_10858 g r, ε T ∈ aux_sym_94 D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have aux_sym_9412 : InjOn ε (aux_sym_10858 g r) := fun T h T' h' e => aux_sym_8753 (hε T h) (e ▸ hε T' h')
  have aux_sym_6690 : ∀ S ⊆ aux_sym_10858 g r, ε '' S = {μ | ∃ T ∈ S, aux_sym_6738 ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T) ⊆ aux_sym_10858 g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact aux_sym_2832.aux_sym_9938 a.G a.l ((aux_sym_9404.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨aux_sym_5355, aux_sym_9412, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => aux_sym_8753 e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (aux_sym_6886 _).2 ⟨⟨{F ∈ aux_sym_4913 D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, aux_sym_6738 ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, of_subgroup_complex_lem_15 D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨aux_sym_5355 T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (aux_sym_2832.aux_sym_220.aux_lem_28813 (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.aux_sym_10487 g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ aux_sym_9078.F.aux_sym_4243 (aux_sym_2832.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (aux_sym_9412.mem_image_iff w t.1).1 (e.ge ⟨aux_sym_5355 T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (aux_sym_9412.mem_image_iff w t'.1).1 (((aux_sym_6886 _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (aux_sym_2832.aux_sym_324 _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, aux_sym_6690 _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, aux_sym_6690 _ (om 𝔥 T)⟩

theorem aux_lem_12754 (d : auxDef_13342) (H : auxDef_11364) : aux_sym_2832.auxDef_9695 aux_sym_2832.AuxNs366 := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ aux_sym_10858 g r, W = aux_sym_10858 g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.aux_sym_3069 (𝓕 := 𝒟.aux_sym_4243) (S := 𝒟.aux_sym_1043) (R := fun p q => q ∈ aux_sym_10858 g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ aux_sym_10858 g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem aux_lem_22704 (aux_sym_7770 : aux_sym_2832.auxDef_7059) (aux_sym_1525 : aux_sym_2832.aux_sym_220.auxDef_3938) (d : auxDef_13342) : auxDef_1454 := fun H => ⟨aux_sym_7770 (aux_lem_12754 d H), aux_sym_1525 (aux_lem_12754 d H)⟩
end AuxNs1671.AuxNs31
