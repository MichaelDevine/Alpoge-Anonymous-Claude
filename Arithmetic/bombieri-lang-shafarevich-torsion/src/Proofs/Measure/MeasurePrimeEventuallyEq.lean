module

public import Proofs.Measure.MeasureLinearMapZmodEq2
public import Proofs.Measure.MeasureFilterEnnrealEq5
public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : aux_sym_3844.{0} K}

theorem aux_eq_lem_7074 (j : N.toAuxStruct26.Hom M.toAuxStruct26) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toAuxStruct26.Hom M.toAuxStruct26) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toAuxStruct26.Hom N.toAuxStruct26, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.aux_sym_1511, hf, hf, hf, φ.aux_sym_1511]
  · exact (hf ι _).trans (by rw [j.aux_eq_lem_2067, φ.aux_eq_lem_2067]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.aux_eq_lem_15408, φ.aux_eq_lem_15408])
  · exact (hf ι _).trans (by rw [j.aux_sym_7875, φ.aux_sym_7875])
  · exact (hf _ _).trans (by rw [j.aux_sym_2216, φ.aux_sym_2216]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.matrix_fld_24, φ.matrix_fld_24]; exact congrArg _ (hf _ A).symm)

theorem aux_eq_lem_16138 (a : AuxStruct247 G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : AuxStruct247 G (M.gen 𝒰)) (j : AuxNs651 a₀ a), j.hom = M.auxDef_11972 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.auxDef_11972 𝒰).app ι) :=
    fun ι _ => aux_sym_3844.aux_injective_lem_88 _ (M.aux_eq_lem_9667 𝒰)
  choose ψ hψ using fun g => aux_eq_lem_7074 (M.auxDef_11972 𝒰) inj ((a.hom g).comp (M.auxDef_11972 𝒰)) fun ι _ A =>
    (M.aux_iff_lem_470 𝒰).2 (aux_sym_3844.aux_mem_lem_587 (a.aux_sym_6360 g ι) (h g) ((M.aux_iff_lem_470 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.auxDef_11972 𝒰, fun ι _ => M.aux_eq_lem_9667 𝒰, hψ⟩, rfl⟩
  · rw [hψ, AuxStruct26.Hom.aux_sym_88, a.one]
  · rw [hψ, hψ, AuxStruct26.Hom.aux_sym_88, AuxStruct26.Hom.aux_sym_88, hψ, AuxStruct26.Hom.aux_sym_88, a.mul]
  · rw [← M.aux_eq_lem_9667 𝒰, hψ, AuxStruct26.Hom.aux_sym_88, a.aux_sym_6360, M.aux_eq_lem_9667]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112

theorem AuxNs112.aux_lem_477 (j : AuxNs651 b a) (X : AuxNs112 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.aux_sym_4638)
    (hH : ∀ φ, AuxNs5229 p φ → X.H φ ∈ Set.range j.aux_sym_4638) : ∃ Y : AuxNs112 b, Eqv (Y.aux_decl_668 j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.aux_sym_4638 := (aux_lem_22905 _ _).injective
  have aux_sym_8653 : ∀ {v}, v ≠ 0 → j.aux_sym_4638 (Function.invFun j.aux_sym_4638 (X.F v)) = X.F v :=
    fun aux_sym_6589 => Function.invFun_eq (hF _ aux_sym_6589)
  have aux_sym_2954 : ∀ {φ}, AuxNs5229 p φ → j.aux_sym_4638 (Function.invFun j.aux_sym_4638 (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.aux_sym_4638 (x ⊞₂ y) = j.aux_sym_4638 x ⊞₂ j.aux_sym_4638 y := aux_sym_1736 _ _
  have h_step_21627 : ∀ x y, aux_sym_6129 x y = aux_sym_6129 (j.aux_sym_4638 x) (j.aux_sym_4638 y) := fun x y => (aux_eq_lem_5471 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
  have h_step_32510 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by
    rw [← aux_eq_lem_14017, ← aux_eq_lem_14017, ← aux_eq_lem_5412]
    exact aux_lem_29642 e₀₁
  refine ⟨{ F v := Function.invFun j.aux_sym_4638 (X.F v)
            H φ := Function.invFun j.aux_sym_4638 (X.H φ)
            fld_196 g d hd := inj ?_
            fld_2958 g φ hφ := inj ?_
            aux_sym_3689 c d hc := by rw [X.aux_sym_3689 c d hc]
            aux_sym_6056 c φ hc := by rw [X.aux_sym_6056 c φ hc]
            mean := ?_
            aux_sym_2786 := (aux_lem_8935 j.hom (j.aux_sym_6360 Unit)).1 ?_
            aux_sym_4337 := ?_
            fld_2261 := ?_
            fld_1046 := ?_
            aux_sym_4246 := inj ?_
            fld_2887 := inj ?_ }, aux_sym_8653 (aux_ne_zero_lem_5 0), aux_sym_2954 (aux_lem_23404 0)⟩
  · rw [j.aux_eq_lem_14431, aux_sym_8653 hd, aux_sym_8653 (g.1.map_ne_zero_iff.2 hd), X.fld_196 g d hd]
  · rw [j.aux_eq_lem_14431, aux_sym_2954 hφ, aux_sym_2954 (hφ.aux_decl_593 g), X.fld_2958 g φ hφ]
  · exact (aux_eq_lem_761 j.hom (j.aux_sym_6360 Unit) _).symm.trans ((congrArg aux_sym_6440.aux_sym_181 (aux_sym_8653 (aux_ne_zero_lem_5 0))).trans X.mean)
  · exact (congrArg₂ aux_sym_6440.aux_sym_9799 (aux_sym_8653 (aux_ne_zero_lem_5 0)) (aux_sym_2954 (aux_lem_23404 0))).mpr X.aux_sym_2786
  · rw [h_step_21627, aux_sym_8653 (aux_ne_zero_lem_5 0), aux_sym_8653 (aux_ne_zero_lem_5 1), X.aux_sym_4337]
  · rw [h_step_21627, aux_sym_8653 (aux_ne_zero_lem_5 0), aux_sym_2954 (aux_lem_23404 1), X.fld_2261]
  · rw [h_step_21627, aux_sym_2954 (aux_lem_23404 0), aux_sym_2954 (aux_lem_23404 1), X.fld_1046]
  · rw [box, box, aux_sym_8653 e₀₁, aux_sym_8653 (aux_ne_zero_lem_5 0), aux_sym_8653 (aux_ne_zero_lem_5 1), X.aux_sym_4246]
  · rw [box, box, aux_sym_2954 h_step_32510, aux_sym_2954 (aux_lem_23404 0), aux_sym_2954 (aux_lem_23404 1), X.fld_2887]

variable {ι : Type}
def aux_decl_72 (𝒢 : ι → AuxNs112 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, AuxNs5229 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem aux_mem_lem_1416 (𝒢 : ι → AuxNs112 a) (g : AuxNs6406 p) : ∀ U ∈ aux_decl_72 𝒢, (a.hom g).app Unit U ∈ aux_decl_72 𝒢 := by
  rintro _ ⟨i, t, ⟨v, aux_sym_6589, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 aux_sym_6589, by rw [← (𝒢 i).fld_196 g v aux_sym_6589]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.aux_decl_593 g, by rw [← (𝒢 i).fld_2958 g φ hφ]; rfl⟩⟩

theorem aux_eq_lem_4769 (O : AuxNs12 K (AuxNs6406 p)) (𝒢 : ι → AuxNs112 O.a) :
    ∃ (h_step_47882 : AuxNs12 K (AuxNs6406 p)) (j : AuxNs651 h_step_47882.a O.a) (h_step_48657 : ι → AuxNs112 h_step_47882.a), (∀ i, Eqv ((h_step_48657 i).aux_decl_668 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.aux_sym_995 (aux_decl_72 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_step_47882.M.aux_sym_995 {S | j.hom.app Unit S ∈ aux_decl_72 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := aux_eq_lem_16138 O.a (aux_decl_72 𝒢) (aux_mem_lem_1416 𝒢)
  have mem : ∀ U ∈ aux_decl_72 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (aux_sym_3844.aux_iff_lem_470 _ _).2 (aux_sym_3844.aux_mem_lem_2453 (.gen hU))
  choose h_step_48657 h_step_1512 using fun i => (𝒢 i).aux_lem_477 j
    (fun v aux_sym_6589 => aux_sym_3844.aux_eq_lem_2968 _ _ fun t => mem _ ⟨i, t, .inl ⟨v, aux_sym_6589, rfl⟩⟩)
    fun φ hφ => aux_sym_3844.aux_eq_lem_2968 _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, h_step_48657, h_step_1512, fun S => ?_, fun κ _ => aux_sym_3844.aux_eq_lem_6981 fun U hU => ?_⟩
  · rw [hj]
    exact (aux_sym_3844.aux_iff_lem_470 _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem eventually_of_filter_lem_5 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : AuxStruct26.AuxNs457 𝒰 κ B) :
    ∀ᶠ n in l, AuxStruct26.AuxNs457 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → AuxNs112 a} {Y : AuxNs112 a} (h : ∀ i, AuxNs415 (𝒢 i) Y)
include h

theorem eventually_filter_mem_lem_12 : ∀ U ∈ aux_decl_72 𝒢, ∀ᶠ n in atTop, aux_sym_6440.AuxNs6352 (Y.f n) (Y.h n) U := by
  have one : ∀ n, finsuppDef_53 p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, aux_sym_6589, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have aux_sym_3399 : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact aux_sym_3399.mono fun n hn => (h i).of_zmod_lem_89 (aux_lem_23404 n) (one n) aux_sym_6589 (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).of_zmod_lem_146 (aux_lem_23404 n) (one n) hφ (.inl hn) t

theorem aux_lem_24730 {S : M.Sub Unit} (hS : S ∈ M.aux_sym_995 (aux_decl_72 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    aux_sym_6440.AuxNs6352 (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.aux_sym_4638 g (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 S := fun g => (aux_eq_lem_13055 _ _ S).trans (by rw [fix])
  refine (aux_lem_2706 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (eventually_of_filter_lem_5 (𝒱 := fun n => {U | aux_sym_6440.AuxNs6352 (Y.f n) (Y.h n) U}) (eventually_filter_mem_lem_12 h) hB).exists
  have aux_sym_4773 : aux_sym_6440.AuxNs6352 (Y.f n) (Y.h n) B := aux_sym_3844.aux_lem_3654 (Y.aux_sym_1109 (aux_lem_23404 n) (by simp))
    (Y.aux_eq_zero_lem_665 (aux_ne_zero_lem_5 n)) (fun _ hU => hU) (aux_sym_3844.aux_mem_lem_2453 hn)
  refine ⟨a.aux_sym_4638 (primeDef_163 p 0 n)⁻¹ (aux_sym_6440.aux_sym_294 B), ?_, ?_⟩
  · have back : a.aux_sym_4638 (primeDef_163 p 0 n) (a.aux_sym_4638 (primeDef_163 p 0 n)⁻¹ (aux_sym_6440.aux_sym_294 B)) = aux_sym_6440.aux_sym_294 B := by
      rw [← AuxStruct247.aux_eq_lem_7609, mul_inv_cancel, AuxStruct247.aux_eq_lem_5438]
    rwa [Set.mem_ofPred_eq, aux_sym_5591, ← a.aux_eq_lem_1536 (primeDef_163 p 0 n), ← a.aux_eq_lem_1536 (primeDef_163 p 0 n) _ (Y.h 0), back, Y.aux_eq_lem_7911,
      Y.aux_eq_lem_9467]
  · rw [← aux_sym_6440.dist_eq_lem_60] at hd
    rw [← fix' (primeDef_163 p 0 n)⁻¹]
    exact ((aux_lem_22905 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end aux_sym_4249.aux_sym_1256
