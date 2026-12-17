module
public import Proofs.Derivation.DerivationMvpolyMatrix47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540

open MvPolynomial AuxNs60 Matrix aux_sym_5167.AuxNs256 AuxNs1443 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}

private theorem aux_mem_lem_1006 (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ aux_sym_2624 R y) : x ∈ aux_sym_2624 B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def AuxNs5045 {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ aux_sym_2624 R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem AuxNs5045.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : AuxNs5045 y h x)
    (hx' : AuxNs5045 y h x') : AuxNs5045 y h (x + x') := by
  obtain ⟨M, hM, aux_sym_7333⟩ := hx
  obtain ⟨N, hN, aux_sym_6804⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [aux_sym_7333 h0, aux_sym_6804 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((aux_sym_2624 R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((aux_sym_2624 R y).algebraMap_mem h) _) hN)

private theorem AuxNs5045.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : AuxNs5045 y h x)
    (hx' : AuxNs5045 y h x') : AuxNs5045 y h (x * x') := by
  obtain ⟨M, hM, aux_sym_7333⟩ := hx
  obtain ⟨N, hN, aux_sym_6804⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [aux_sym_7333 h0, aux_sym_6804 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem AuxNs5045.aux_lem_528 {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ aux_sym_2624 R y) :
    AuxNs5045 y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem aux_lem_7261 {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ aux_sym_2624 (aux_decl_45 K h) y) : AuxNs5045 y h x := by
  have hbase : ∀ b ∈ aux_decl_45 K h, AuxNs5045 y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact AuxNs5045.aux_lem_528 (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact AuxNs5045.aux_lem_528 ((aux_sym_2624 R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact AuxNs5045.aux_lem_528 (aux_mem_lem_344 R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem deriv_sum_eq_lem_4 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : AuxNs4935 F B) (c : F.fld_1262) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ aux_sym_2624 B F.coord) ∧
      (∀ m, V m ∈ aux_sym_2624 R F.coord) ∧ ∀ j, F.fld_1612 c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.fld_1200.gradient F.origin c
  rw [π.fld_2633] at hgr
  have hy : F.coord F.origin ≠ 0 := F.aux_sym_9665 F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ aux_sym_2624 B F.coord) ∧
      (∀ m, V m ∈ aux_sym_2624 R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.fld_1612 c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.fld_1612 c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v aux_sym_6589 =>
    obtain ⟨w, hw, a, b, rfl⟩ := aux_sym_6589
    have hw' : w / F.coord F.origin ^ 2 ∈ aux_sym_2624 B F.coord := (linearMapDef_50 B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (aux_mem_lem_344 B _ a F.origin))
      · exact mul_mem hw' (aux_mem_lem_344 B _ b F.origin)
    · cases t
      · exact aux_mem_lem_344 R _ b F.origin
      · exact aux_mem_lem_344 R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ aux_sym_6589 hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := aux_sym_6589
    obtain ⟨κ', _, U', V', hU', hV', h_step_30158⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, h_step_30158 j]
    rfl
  | smul r v _ aux_sym_6589 =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := aux_sym_6589
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((aux_sym_2624 B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem alg_hom_sum_eq_of_deriv_lem {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : AuxNs4935 F B) (L : Fin g → aux_sym_2624 B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.aux_sym_257 i) * ev (L i v) = π.fld_1200.field π.base i v) {E : Type}
    (ι : E → F.fld_1262) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → aux_sym_2624 B F.coord)
    (hrep : ∀ j, F.fld_1612 (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (algHomDef_139 π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.aux_sym_257 a) := by
    unfold AuxNs4935.aux_sym_257 auxDef_9852
    split_ifs
    · exact isUnit_one
    · exact π.fld_1266
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, algHomDef_139, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.fld_1200.field π.base a f =
      ∑ j, π.fld_1200.aux_sym_9082 π.base a j * F.deriv j f := fun f => by
    rw [π.fld_1200.measure_matrix_lem_2, ← π.fld_1200.measure_matrix_lem]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.aux_sym_257 a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.fld_1200.aux_sym_9082 π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.fld_1200.alg_hom_sum_eq_lem_12 π.base a (ι e)
  rw [π.fld_2633, π.aux_sym_4906] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem aux_sym_6068 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : AuxNs4935 F B} {𝒟 : auxDef_12311 F B T} (hs : π.AuxNs1447 𝒟) (c : F.fld_219) :
    𝒟.pole c = 𝒟.red ↑(auxDef_6989 B F.aux_sym_9665 F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (aux_decl_45 K h) T] [CommRing T']
  [Algebra (aux_decl_45 K h') T']

private theorem eq_of_alg_hom_lem_171 {aux_sym_953 h_step_3277 : Type} [CommRing aux_sym_953] [Algebra T aux_sym_953] [CommRing h_step_3277]
    [Algebra T' h_step_3277] {n n' : ℕ}
    {𝒟 : aux_sym_2482 g n n' F.fld_219 (aux_decl_45 K h) (aux_sym_2624 (aux_decl_45 K h) F.coord) T aux_sym_953}
    {h_step_43268 : aux_sym_2482 g n n' F.fld_219 (aux_decl_45 K h') (aux_sym_2624 (aux_decl_45 K h') F.coord) T' h_step_3277}
    (hb : 𝒟.base = algebraMap (aux_decl_45 K h) T) (hb' : h_step_43268.base = algebraMap (aux_decl_45 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹)
    (hp' : ∀ c, h_step_43268.pole c = h_step_43268.red ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c)⁻¹)
    (ψ : 𝒟.AuxStruct202 h_step_43268)
    (hc : ∀ r, ψ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T (algebraMap R _ r)) =
      algebraMap (aux_decl_45 K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ aux_sym_2624 R F.coord) (h₁ : x ∈ aux_sym_2624 (aux_decl_45 K h) F.coord)
    (h₂ : x ∈ aux_sym_2624 (aux_decl_45 K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = h_step_43268.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹) =
      h_step_43268.red ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.fld_1696]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)) =
      h_step_43268.red ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := h_step_43268.red ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : aux_sym_2624 (aux_decl_45 K h) F.coord) =
        ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin a) *
          ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.aux_sym_9665 F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : aux_sym_2624 (aux_decl_45 K h') F.coord) =
        ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin a) *
          ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.aux_sym_9665 F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : aux_sym_2624 (aux_decl_45 K h) F.coord) =
        algebraMap (aux_decl_45 K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : aux_sym_2624 (aux_decl_45 K h') F.coord) =
        algebraMap (aux_decl_45 K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.aux_sym_6228, h_step_43268.aux_sym_6228, ψ.alg_hom_fld_15, hb, hb', hc]
  | add x x' hx hx' ihx h_step_17818 =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : aux_sym_2624 (aux_decl_45 K h) F.coord) =
        ⟨x, aux_mem_lem_1006 (aux_decl_45 K h) hx⟩ + ⟨x', aux_mem_lem_1006 (aux_decl_45 K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : aux_sym_2624 (aux_decl_45 K h') F.coord) =
        ⟨x, aux_mem_lem_1006 (aux_decl_45 K h') hx⟩ + ⟨x', aux_mem_lem_1006 (aux_decl_45 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (aux_mem_lem_1006 (aux_decl_45 K h) hx) (aux_mem_lem_1006 (aux_decl_45 K h') hx), h_step_17818 (aux_mem_lem_1006 (aux_decl_45 K h) hx') (aux_mem_lem_1006 (aux_decl_45 K h') hx')]
  | mul x x' hx hx' ihx h_step_17818 =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : aux_sym_2624 (aux_decl_45 K h) F.coord) =
        ⟨x, aux_mem_lem_1006 (aux_decl_45 K h) hx⟩ * ⟨x', aux_mem_lem_1006 (aux_decl_45 K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : aux_sym_2624 (aux_decl_45 K h') F.coord) =
        ⟨x, aux_mem_lem_1006 (aux_decl_45 K h') hx⟩ * ⟨x', aux_mem_lem_1006 (aux_decl_45 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (aux_mem_lem_1006 (aux_decl_45 K h) hx) (aux_mem_lem_1006 (aux_decl_45 K h') hx), h_step_17818 (aux_mem_lem_1006 (aux_decl_45 K h) hx') (aux_mem_lem_1006 (aux_decl_45 K h') hx')]

private theorem alg_hom_lem_87 {aux_sym_953 h_step_3277 : Type} [CommRing aux_sym_953] [Algebra T aux_sym_953] [CommRing h_step_3277]
    [Algebra T' h_step_3277] {n n' : ℕ} {π : AuxNs4935 F (aux_decl_45 K h)} {π' : AuxNs4935 F (aux_decl_45 K h')}
    {𝒟 : aux_sym_2482 g n n' F.fld_219 (aux_decl_45 K h) (aux_sym_2624 (aux_decl_45 K h) F.coord) T aux_sym_953}
    {h_step_43268 : aux_sym_2482 g n n' F.fld_219 (aux_decl_45 K h') (aux_sym_2624 (aux_decl_45 K h') F.coord) T' h_step_3277}
    (hb : 𝒟.base = algebraMap (aux_decl_45 K h) T) (hb' : h_step_43268.base = algebraMap (aux_decl_45 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹)
    (hp' : ∀ c, h_step_43268.pole c = h_step_43268.red ↑(auxDef_6989 (aux_decl_45 K h') F.aux_sym_9665 F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (aux_decl_45 K h) K (π.aux_sym_257 i) * (𝒟.derivation_fld i v : K) =
      π.fld_1200.field π.base i v)
    (hf' : ∀ i v, algebraMap (aux_decl_45 K h') K (π'.aux_sym_257 i) * (h_step_43268.derivation_fld i v : K) =
      π'.fld_1200.field π'.base i v) (ψ : 𝒟.AuxStruct202 h_step_43268)
    (hc : ∀ r, ψ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T (algebraMap R _ r)) =
      algebraMap (aux_decl_45 K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.fld_1262) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T (algHomDef_139 π ι e i))) =
      fun i => algebraMap (aux_decl_45 K h') T' (algHomDef_139 π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := deriv_sum_eq_lem_4 π (ι e)
  choose N hN aux_sym_6804 using fun m => aux_lem_7261 F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have h_step_51876 : H ∈ aux_sym_2624 R F.coord := (aux_sym_2624 R F.coord).algebraMap_mem h
  have aux_sym_8203 : ∀ m, H ^ M * U m ∈ aux_sym_2624 R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem h_step_51876 _) (hN m)
  have aux_sym_7333 : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => aux_sym_6804 m h0
  let V₁ : κ → aux_sym_2624 (aux_decl_45 K h) F.coord := fun m => ⟨V m, aux_mem_lem_1006 _ (hV m)⟩
  let V₂ : κ → aux_sym_2624 (aux_decl_45 K h') F.coord := fun m => ⟨V m, aux_mem_lem_1006 _ (hV m)⟩
  have hc₁ := alg_hom_sum_eq_of_deriv_lem π _ _ hf ι e U V₁ hrep
  have hc₂ := alg_hom_sum_eq_of_deriv_lem π' _ _ hf' ι e U V₂ hrep
  let χ : aux_sym_2624 (aux_decl_45 K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : aux_sym_2624 (aux_decl_45 K h) F.coord := ⟨H ^ M, aux_mem_lem_1006 _ (pow_mem h_step_51876 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, aux_sym_7333 h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ aux_sym_2624 (aux_decl_45 K h) F.coord :=
        (aux_sym_2624 (aux_decl_45 K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, aux_mem_lem_1006 _ h_step_51876⟩ : aux_sym_2624 (aux_decl_45 K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (aux_decl_45 K h) (aux_sym_2624 (aux_decl_45 K h) F.coord) (algHomDef_139 π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.derivation_fld a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, h_step_43268.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (eq_of_alg_hom_lem_171 hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply h_step_43268.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T
      (algHomDef_139 π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * h_step_43268.red (h_step_43268.derivation_fld b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T (algHomDef_139 π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.alg_hom_fld_15, ← hb, ← 𝒟.aux_sym_6228, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.fld_181]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (h_step_43268.fld_181 b (V₂ m)).symm.trans ((congrArg (h_step_43268.field b) (hV₂ m)).trans
      (ψ.sum_fld_2 b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_step_3967 : χ u = h_step_43268.red ⟨H ^ M, aux_mem_lem_1006 _ (pow_mem h_step_51876 _)⟩ :=
    eq_of_alg_hom_lem_171 hb hb' hp hp' ψ hc (pow_mem h_step_51876 _) _ _
  have h_step_14736 : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      h_step_43268.red ⟨H ^ M * U m, aux_mem_lem_1006 _ (aux_sym_8203 m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (eq_of_alg_hom_lem_171 hb hb' hp hp' ψ hc (aux_sym_8203 m) _ _)
  have h_step_33604 : χ u * algebraMap T' _ (algebraMap (aux_decl_45 K h') T' (algHomDef_139 π' ι e b)) =
      h_step_43268.red (⟨H ^ M, aux_mem_lem_1006 _ (pow_mem h_step_51876 _)⟩ *
        algebraMap (aux_decl_45 K h') (aux_sym_2624 (aux_decl_45 K h') F.coord) (algHomDef_139 π' ι e b)) := by
    simp only [RingHom.map_mul, h_step_43268.aux_sym_6228, hb', h_step_3967]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ h_step_33604.symm)
  simp only [Finset.mul_sum, ← mul_assoc, h_step_14736, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (aux_decl_45 K h') (aux_sym_2624 (aux_decl_45 K h') F.coord) (algHomDef_139 π' ι e b) :
    aux_sym_2624 (aux_decl_45 K h') F.coord) : K) = algebraMap (aux_decl_45 K h') K (algHomDef_139 π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem aux_lem_28646 : auxDef_7155 := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.aux_sym_9295 (algebraMap (aux_decl_45 K h) T (algebraMap R _ r)) =
      algebraMap (aux_decl_45 K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.fld_1938 (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.aux_sym_9295 (P.aux_sym_3970.base (algHomDef_139 P.patch ι e i))) =
    fun i => P'.aux_sym_3970.base (algHomDef_139 P'.patch ι e i)
  rw [e₁, e₂]
  exact alg_hom_lem_87 P.standard.1 P'.standard.1 (aux_sym_6068 P.standard) (aux_sym_6068 P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.toAuxStruct202 hc ι e

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540
