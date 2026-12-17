module

public import Proofs.Measure.MeasureLinearMapZmodEq4
public import Proofs.Measure.MeasureFilterEnnrealEq10
public import Proofs.Measure.MeasureMatrixSubmoduleLe3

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
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            aux_sym_2216 := fun t A => hj _ ?_, matrix_fld_24 := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, AuxStruct26.Hom.aux_sym_1511, AuxStruct26.Hom.aux_eq_lem_2067, AuxStruct26.Hom.aux_eq_lem_15408, AuxStruct26.Hom.aux_sym_7875]
  · exact (hs _ _).trans (by rw [φ.aux_sym_2216, j.aux_sym_2216]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.matrix_fld_24, j.matrix_fld_24]; exact congrArg _ (hs _ B).symm)

theorem aux_eq_lem_16138 (a : AuxStruct247 G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : AuxStruct247 G (M.gen 𝒰)) (j : AuxNs651 a₀ a), j.hom = M.auxDef_11972 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.auxDef_11972 𝒰).app ι) :=
    fun ι _ => aux_sym_3844.aux_injective_lem_88 _ (aux_sym_3844.aux_eq_lem_9667 M 𝒰)
  choose ψ e using fun g => aux_eq_lem_7074 (M.auxDef_11972 𝒰) inj ((a.hom g).comp (M.auxDef_11972 𝒰))
    fun ι _ A => (aux_sym_3844.aux_iff_lem_470 M 𝒰).2
      (aux_sym_3844.aux_mem_lem_587 (a.aux_sym_6360 g ι) (h g) ((aux_sym_3844.aux_iff_lem_470 M 𝒰).1 ⟨A, rfl⟩))
  simp only [AuxStruct26.Hom.aux_sym_88] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            aux_sym_6360 := fun g ι _ S => by have := a.aux_sym_6360 g ι ((M.auxDef_11972 𝒰).app ι S); rwa [← e] at this },
    ⟨M.auxDef_11972 𝒰, fun ι _ S => aux_sym_3844.aux_eq_lem_9667 M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112

theorem AuxNs112.aux_lem_477 (j : AuxNs651 b a) (X : AuxNs112 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.aux_sym_4638)
    (hH : ∀ φ, AuxNs5229 p φ → X.H φ ∈ Set.range j.aux_sym_4638) : ∃ Y : AuxNs112 b, Eqv (Y.aux_decl_668 j) X := by
  have inj : Function.Injective j.aux_sym_4638 := (aux_lem_22905 j.hom (j.aux_sym_6360 Unit)).injective
  have box : ∀ x y, j.aux_sym_4638 (x ⊞₂ y) = j.aux_sym_4638 x ⊞₂ j.aux_sym_4638 y := aux_sym_1736 j.hom (j.aux_sym_6360 Unit)
  have h_step_21627 : ∀ x y, aux_sym_6129 (j.aux_sym_4638 x) (j.aux_sym_4638 y) = aux_sym_6129 x y := aux_eq_lem_5471 j.hom (j.aux_sym_6360 Unit)
  have aux_sym_2786 : ∀ {x y}, aux_sym_6440.aux_sym_9799 (j.aux_sym_4638 x) (j.aux_sym_4638 y) ↔ aux_sym_6440.aux_sym_9799 x y := aux_lem_8935 j.hom (j.aux_sym_6360 Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.aux_sym_4638 (X.F v)
  let H φ := Function.invFun j.aux_sym_4638 (X.H φ)
  have h_step_28570 : ∀ v ≠ 0, j.aux_sym_4638 (F v) = X.F v := fun v aux_sym_6589 => Function.invFun_eq (hF v aux_sym_6589)
  have aux_sym_1369 : ∀ φ, AuxNs5229 p φ → j.aux_sym_4638 (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have aux_sym_1305 := h_step_28570 _ (aux_ne_zero_lem_5 0)
  have f1 := h_step_28570 _ (aux_ne_zero_lem_5 1)
  have h0 := aux_sym_1369 _ (aux_lem_23404 0)
  have h1 := aux_sym_1369 _ (aux_lem_23404 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
  have fin : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, fld_196 := fun g d hd => inj ?_, fld_2958 := fun g φ hφ => inj ?_
            aux_sym_3689 := fun c d hc => congrArg (Function.invFun j.aux_sym_4638) (X.aux_sym_3689 c d hc)
            aux_sym_6056 := fun c φ hc => congrArg (Function.invFun j.aux_sym_4638) (X.aux_sym_6056 c φ hc)
            mean := ?_, aux_sym_2786 := aux_sym_2786.1 (by rw [aux_sym_1305, h0]; exact X.aux_sym_2786)
            aux_sym_4337 := ?_, fld_2261 := ?_, fld_1046 := ?_, aux_sym_4246 := inj ?_, fld_2887 := inj ?_ }, aux_sym_1305, h0⟩
  · rw [j.aux_eq_lem_14431, h_step_28570 d hd, X.fld_196 g d hd, h_step_28570 _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.aux_eq_lem_14431, aux_sym_1369 φ hφ, X.fld_2958 g φ hφ]
    exact (aux_sym_1369 _ (hφ.aux_decl_593 g)).symm
  · have := X.mean
    rw [← aux_sym_1305] at this
    exact (aux_eq_lem_761 j.hom (j.aux_sym_6360 Unit) _).symm.trans this
  · rw [← h_step_21627, aux_sym_1305, f1]; exact X.aux_sym_4337
  · rw [← h_step_21627, aux_sym_1305, h1]; exact X.fld_2261
  · rw [← h_step_21627, h0, h1]; exact X.fld_1046
  · rw [box, box, h_step_28570 _ ne, aux_sym_1305, f1]; exact X.aux_sym_4246
  · rw [box, box, aux_sym_1369 _ fin, h0, h1]; exact X.fld_2887

variable {ι : Type}
def aux_decl_72 (𝒢 : ι → AuxNs112 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, AuxNs5229 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem aux_mem_lem_1416 (𝒢 : ι → AuxNs112 a) (g : AuxNs6406 p) :
    ∀ U ∈ aux_decl_72 𝒢, (a.hom g).app Unit U ∈ aux_decl_72 𝒢 := by
  rintro _ ⟨i, t, ⟨v, aux_sym_6589, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 aux_sym_6589,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).fld_196 g v aux_sym_6589)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.aux_decl_593 g, congrArg (fun x : M.F => x.step t) ((𝒢 i).fld_2958 g φ hφ)⟩⟩

theorem aux_eq_lem_4769 (O : AuxNs12 K (AuxNs6406 p)) (𝒢 : ι → AuxNs112 O.a) :
    ∃ (h_step_47882 : AuxNs12 K (AuxNs6406 p)) (j : AuxNs651 h_step_47882.a O.a) (h_step_48657 : ι → AuxNs112 h_step_47882.a),
      (∀ i, Eqv ((h_step_48657 i).aux_decl_668 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.aux_sym_995 (aux_decl_72 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_step_47882.M.aux_sym_995 {S | j.hom.app Unit S ∈ aux_decl_72 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := aux_eq_lem_16138 O.a (aux_decl_72 𝒢) (aux_mem_lem_1416 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.aux_sym_995 (aux_decl_72 𝒢) Unit := by
    rw [hj]; exact aux_sym_3844.aux_sym_2990
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ aux_decl_72 𝒢) → x ∈ Set.range j.aux_sym_4638 := fun x hx =>
    aux_sym_3844.aux_eq_lem_2968 j.hom (j.aux_sym_6360 Unit) fun t => range ▸ aux_sym_3844.aux_mem_lem_2453 (.gen (hx t))
  choose h_step_48657 h_step_1512 using fun i => AuxNs112.aux_lem_477 j (𝒢 i)
    (fun v aux_sym_6589 => lift _ fun t => ⟨i, t, .inl ⟨v, aux_sym_6589, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (aux_decl_72 𝒢), a₀, (aux_eq_lem_13353 j.aux_sym_10573.toAuxStruct334).symm.trans O.one⟩, j, h_step_48657, h_step_1512,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact aux_sym_3844.aux_eq_lem_15176

theorem eventually_of_filter_lem_5 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : AuxStruct26.AuxNs457 𝒰 κ B) :
    ∀ᶠ n in l, AuxStruct26.AuxNs457 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → AuxNs112 a} {Y : AuxNs112 a} (h : ∀ i, AuxNs415 (𝒢 i) Y)
include h

theorem eventually_filter_mem_lem_12 : ∀ U ∈ aux_decl_72 𝒢, ∀ᶠ n in atTop, aux_sym_6440.AuxNs6352 (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, aux_sym_6589, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).of_zmod_lem_89 (aux_lem_23404 n) (by simp) aux_sym_6589 (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).of_zmod_lem_146 (aux_lem_23404 n) (by simp) hφ (.inl hn) t

theorem aux_lem_24730 {S : M.Sub Unit} (hS : S ∈ M.aux_sym_995 (aux_decl_72 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    aux_sym_6440.AuxNs6352 (Y.f 0) (Y.h 0) S := by
  refine (aux_lem_2706 (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (eventually_of_filter_lem_5 (𝒱 := fun n => {U | aux_sym_6440.AuxNs6352 (Y.f n) (Y.h n) U})
    (eventually_filter_mem_lem_12 h) hB).exists
  have aux_sym_878 := aux_sym_3844.aux_lem_3654 (Y.aux_sym_1109 (aux_lem_23404 n) (by simp)) (Y.aux_eq_zero_lem_665 (aux_ne_zero_lem_5 n))
    (fun U hU => hU) (aux_sym_3844.aux_mem_lem_2453 hn)
  set g := primeDef_163 p 0 n
  have f : a.aux_sym_4638 g (Y.f n) = Y.f 0 := by rw [Y.fld_196 g _ (aux_ne_zero_lem_5 n)]; simp [g, primeDef_163]
  have f' : a.aux_sym_4638 g (Y.h n) = Y.h 0 := by
    rw [Y.fld_2958 g _ (aux_lem_23404 n)]; exact congrArg Y.H (by simp [g, primeDef_163])
  have d := aux_sym_3844.aux_eq_lem_5989 (a.hom g) (a.aux_sym_6360 g Unit) S B
  rw [fix g] at d
  refine ⟨aux_sym_6440.aux_sym_294 ((a.hom g).app Unit B), ?_, ?_⟩
  · show aux_sym_6129 _ (Y.f 0) + aux_sym_6129 _ (Y.h 0) = 0
    rw [← f, ← f', ← aux_eq_lem_13055 (a.hom g) (a.aux_sym_6360 g Unit), AuxStruct247.aux_sym_4638, aux_eq_lem_5471, AuxStruct247.aux_sym_4638, aux_eq_lem_5471]
    exact aux_sym_878
  · rw [← d, ← aux_sym_6440.dist_eq_lem_60] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end aux_sym_4249.aux_sym_1256
