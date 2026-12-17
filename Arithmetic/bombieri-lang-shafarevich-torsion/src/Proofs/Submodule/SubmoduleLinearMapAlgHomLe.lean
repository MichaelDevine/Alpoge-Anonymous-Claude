module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

private theorem submodule_le_lem_19 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    aux_sym_2433 B y m ≤ Submodule.span B (Set.range (aux_sym_4545 y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [aux_sym_2433, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [aux_sym_4545]⟩)
  | succ m ih =>
    rw [aux_sym_2433, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [aux_sym_4545, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : AuxNs4935 F B} {π' : AuxNs4935 F B'} {𝒟 : auxDef_12311 F B T} {h_step_43268 : auxDef_12311 F B' T'}
  {φ : 𝒟.AuxStruct150 h_step_43268}

private theorem aux_eq_lem_1075 (hφ : auxDef_155 π π' φ) (a : F.fld_219) :
    φ.onFun (auxDef_3034 F B T a) = auxDef_3034 F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (auxDef_6989 B F.aux_sym_9665 F.origin a : aux_sym_2624 B F.coord)) =
    (1 : T') ⊗ₜ (auxDef_6989 B' F.aux_sym_9665 F.origin a : aux_sym_2624 B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem alg_hom_eq_lem_316 (hs : π.AuxNs1447 𝒟) (hs' : π'.AuxNs1447 h_step_43268) (b : B) :
    φ.aux_sym_9295 (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.aux_eq_lem_3021 b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem aux_eq_lem_12595 (t : T) (z : T ⊗[B] aux_sym_2624 B F.coord) :
    φ.onFun (t • z) = φ.aux_sym_9295 t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.alg_hom_fld_15, ← Algebra.smul_def]

variable (π π' φ) in
private def AuxNs5572 (t : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] aux_sym_2433 B' F.coord (F.order + 2),
    auxDef_11666 F B' T' _ t' = φ.onFun (auxDef_11666 F B T _ t) ∧
      ∀ l, linearMapDef_110 B' T' (π'.form l) t' = φ.aux_sym_9295 (linearMapDef_110 B T (π.form l) t)

private theorem AuxNs5572.add {t s : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)}
    (ht : AuxNs5572 π π' φ t) (hs : AuxNs5572 π π' φ s) : AuxNs5572 π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem of_alg_hom_lem_106 (hφ : auxDef_155 π π' φ) (hs : π.AuxNs1447 𝒟)
    (hs' : π'.AuxNs1447 h_step_43268) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)) : AuxNs5572 π π' φ t := by
  have hle : Submodule.span B (Set.range (aux_sym_4545 F.coord : (Fin (F.order + 2) → _) → K)) ≤
      aux_sym_2433 B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (aux_sym_4486 B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, aux_sym_4595⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, AuxNs5572 π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (submodule_le_lem_19 F.coord _ aux_sym_4595) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.aux_sym_9295 r ⊗ₜ ⟨aux_sym_4545 F.coord γ, aux_sym_4486 _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [linearMapDef_110, π.fld_1752, π'.fld_1752, Algebra.smul_def,
          alg_hom_eq_lem_316 hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : aux_sym_2433 B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem aux_lem_14807 (h_step_52168 : auxDef_7052 F B T) (hs : π.AuxNs1447 𝒟) (ω : 𝒟.aux_sym_4531)
    (E : Fin g → F.fld_1262) (j : Fin g) :
    ∃ t, algebraMap B T (π.fld_1200.minor π.base) • auxDef_11666 F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i ∈
      𝒟.aux_decl_58 (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((h_step_52168.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.fld_1266.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem alg_hom_sum_lem_6 (hF : matrixDetAlgHomDef_2) (hφ : auxDef_155 π π' φ)
    (hs : π.AuxNs1447 𝒟) (hs' : π'.AuxNs1447 h_step_43268)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.aux_sym_4531)
    (E : Fin g → F.fld_1262) (j : Fin g) {t : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] aux_sym_2433 B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.fld_1200.minor π.base) • auxDef_11666 F B T _ t =
      ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i)
    (ht' : auxDef_11666 F B' T' _ t' = φ.onFun (auxDef_11666 F B T _ t)) :
    algebraMap B' T' (π'.fld_1200.minor π'.base) • auxDef_11666 F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.aux_decl_4 E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] aux_sym_2624 B' F.coord) b := by
  have aux_sym_2099 : ∀ E, φ.onBase (π.fld_1200.minor E) = π'.fld_1200.minor E := fun E => by
    rw [π.aux_sym_4906, hR, π'.aux_sym_4906]
  have hw : ∀ i, φ.onBase (π.aux_sym_257 i) = auxDef_9852 (π'.fld_1200.minor π.base) i := by
    intro i
    simp only [AuxNs4935.aux_sym_257, auxDef_9852]
    split_ifs <;> simp [aux_sym_2099]
  have h_step_47478 := fun b i => hφ.2.2 b i
  simp only [AuxNs4935.aux_decl_4, map_mul, aux_sym_2099, hw] at h_step_47478
  have h := congrArg φ.onFun ht
  simp only [aux_eq_lem_12595, map_sum, ← ht', alg_hom_eq_lem_316 hs hs', AuxNs4935.aux_decl_4, map_mul, aux_sym_2099,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.fld_1200.minor π.base)) := by
    simpa [aux_sym_2099] using (π.fld_1266.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [aux_sym_2482.AuxStruct202.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have aux_sym_4494 := (hF B' K F.fld_219 F.fld_1262 g F.coord π'.fld_1200 π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, aux_sym_4494, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [AuxNs4935.aux_decl_4, map_mul]
  linear_combination (-algebraMap B' T' (π'.fld_1200.minor (Function.update E j (π'.base b))))
    * h_step_47478 b a

theorem aux_lem_4728 : auxDef_8141 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_43268 μ μ' φ h_step_52168 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => aux_eq_lem_1075 hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := aux_lem_14807 h_step_52168 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := of_alg_hom_lem_106 hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (alg_hom_sum_lem_6 hF hφ hs hs' hR ω E j ht ht'₁)]

end aux_sym_5167.aux_sym_6953.AuxNs1443
