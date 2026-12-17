module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

private theorem mem_of_alg_hom_subalgebra_lem_2 {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem aux_mem_lem_14 (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  mem_of_alg_hom_subalgebra_lem_2 (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def ringHomAlgHomDef_12 (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    aux_sym_2624 B y →+* aux_sym_2624 B' y :=
  RingHom.codRestrict (aux_sym_2624 B y).val.toRingHom (aux_sym_2624 B' y) fun v => aux_mem_lem_14 hβ _ v.2

private theorem alg_hom_eq_lem_361 (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    ringHomAlgHomDef_12 y hβ (algebraMap B (aux_sym_2624 B y) b) = algebraMap B' (aux_sym_2624 B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem aux_eq_lem_8485 {𝒟 : auxDef_12311 F B T} (h_step_23599 : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : aux_sym_2624 B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.derivation_fld a v := by
  have h := 𝒟.fld_181 a v
  rw [h_step_23599, h_step_23599] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem aux_lem_17875 (π : AuxNs4935 F B) (i : Fin g) : IsUnit (π.aux_sym_257 i) := by
  unfold AuxNs4935.aux_sym_257 auxDef_9852
  split_ifs
  exacts [isUnit_one, π.fld_1266]

private theorem aux_eq_lem_9704 {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : AuxNs4935 F B)
    (π' : AuxNs4935 F B') (E : Fin g → F.fld_1262) (i : Fin g) (f : K) :
    π'.fld_1200.field E i f = π.fld_1200.field E i f := by
  simp_rw [AuxNs1344.measure_matrix_lem_2, π.aux_sym_3572, π'.aux_sym_3572, π.fld_2633, π'.fld_2633,
    π.deriv_eq, π'.deriv_eq]

theorem aux_lem_2861 : auxDef_11729 := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_43268 β j hβ hj hs hs'
  obtain ⟨-, h_step_23599, hlc, hch, h_step_52772, -, h_step_16375⟩ := hs
  obtain ⟨-, h_step_30032, h_step_48970, h_step_21128, h_step_52745, -, h_step_48608⟩ := hs'
  set incl := ringHomAlgHomDef_12 F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (aux_sym_2624 B F.coord) (T' ⊗[B'] aux_sym_2624 B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (alg_hom_eq_lem_361 F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_step_40667 : ∀ a, Units.map ψ.toMonoidHom (auxDef_3034 F B T a) = auxDef_3034 F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.aux_sym_257 b * (β : B →+* B') (π.fld_1200.minor π.base)) :=
    fun b => (aux_lem_17875 π' b).mul (π.fld_1266.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.aux_sym_257 b * (β : B →+* B') (π.fld_1200.minor π.base)) *
        (β : B →+* B') (π.aux_decl_4 π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have h_step_36023 : ∀ b a, algebraMap B' K (π'.aux_sym_257 b * (β : B →+* B') (π.fld_1200.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.aux_decl_4 π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have h_step_2030 : ∀ b v, h_step_43268.derivation_fld b (incl v) = ∑ a, m b a • incl (𝒟.derivation_fld a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.aux_sym_257 b * (β : B →+* B') (π.fld_1200.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.derivation_fld a v) : aux_sym_2624 B' F.coord) : K) =
          ∑ a, algebraMap B K (π.fld_1200.minor (Function.update π'.base b (π.base a))) *
            π.fld_1200.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, h_step_36023, AuxNs4935.aux_decl_4, map_mul,
        mul_assoc, ← h_step_16375 a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.fld_1200 π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, h_step_48608, AlgHom.coe_toRingHom, hβ, aux_eq_lem_9704 π π']
    rfl
  refine ⟨{
      aux_sym_9295 := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      alg_hom_fld_15 := halg
      fld_2804 := fun c z hz => ?_
      fld_1696 := fun c => ?_
      sum_fld_2 := fun b z => ?_
      onBase := β
      ring_hom_fld_5 := incl
      alg_hom_fld_37 := alg_hom_eq_lem_361 F.coord hβ
      fld_2688 := fun v => by rw [h_step_23599, h_step_30032, hψ', map_one]
      fld_1017 := fun c v aux_sym_6589 => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [h_step_21128]
    refine mem_of_alg_hom_subalgebra_lem_2 ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← h_step_40667 a, ← h_step_40667 c, ← map_inv, ← map_mul]
    rfl
  · rw [h_step_52772, h_step_52745, ← h_step_40667 c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', aux_eq_lem_8485 h_step_30032, h_step_2030, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [aux_eq_lem_8485 h_step_23599, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at aux_sym_6589
    rw [h_step_48970]
    exact ((hC B' K _ F.coord F.aux_sym_9665 F.origin).1 c _).2
      (aux_mem_lem_14 hβ _ (((hC B K _ F.coord F.aux_sym_9665 F.origin).1 c v).1 aux_sym_6589))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end aux_sym_5167.aux_sym_6953.AuxNs1443
