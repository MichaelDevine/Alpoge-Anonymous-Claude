module

public import Proofs.Measure.MeasureFilterDistLe29
public import Proofs.Measure.MeasureEventuallyFilter26

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open aux_sym_10020

theorem aux_sym_6440.aux_sym_9799.dist_of_nnreal_lem_2 {L : Type*} [aux_sym_7861 L] {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x') (A : ℝ≥0) :
    dist x' (x'.aux_decl_133 A) = dist x (x.aux_decl_133 A) := by
  have e : ∀ z : aux_sym_6440 L, dist z (z.aux_decl_133 A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.aux_decl_3) := fun z => by
    rw [← aux_sym_6440.integral_dist_eq_of_nnreal_lem, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.aux_decl_3, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  {x x' : ∀ i, aux_sym_6440 (L i)}

theorem aux_sym_6440.AuxNs2532.aux_sym_2786 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (h : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (x' i)) : aux_sym_6440.AuxNs2532 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).dist_of_nnreal_lem_2]

theorem aux_sym_6440.AuxNs2532.of_tendsto_nhds_lem_7 (hx : aux_sym_6440.AuxNs2532 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : aux_sym_6440.AuxNs2532 𝒰 x' :=
  aux_sym_6440.AuxNs2532.aux_lem_546 fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace aux_sym_7861.AuxNs398
variable (U : aux_sym_7861.AuxNs398 𝒰 L N)

theorem eq_of_tendsto_nhds_lem_2 (hx : aux_sym_6440.AuxNs2532 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.aux_decl_25 x = U.aux_decl_25 x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_nhds_lem_268 hx (hx.of_tendsto_nhds_lem_7 h)) h)

theorem aux_lem_33044 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (h : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (x' i)) :
    aux_sym_6440.aux_sym_9799 (U.aux_decl_25 x) (U.aux_decl_25 x') := by
  have e := (U.aux_eq_lem_11431 hx (hx.aux_sym_2786 h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (aux_sym_6440.const 0 : aux_sym_6440 (L i)) from
    funext fun i => (h i).trans aux_sym_6440.aux_eq_lem_274, (U.aux_lem_315 0).2, ← aux_sym_6440.aux_eq_lem_274] at e
  exact e.symm

theorem aux_lem_13742 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (hx' : aux_sym_6440.AuxNs2532 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, aux_sym_6440.AuxNs6352 (x i) (x' i) (S i)) :
    aux_sym_6440.AuxNs6352 (U.aux_decl_25 x) (U.aux_decl_25 x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.aux_eq_lem_1514 S
  have t := (U.tendsto_nhds_lem_260 hS hx).add (U.tendsto_nhds_lem_260 hS hx')
  rw [hS'] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end aux_sym_7861.AuxNs398
end Lattice

namespace aux_sym_3844
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem eq_of_nnreal_lem_298 {M : aux_sym_3844.{u} R} (x : M.F) (A : ℝ≥0) :
    (auxDef_12351 ι x).aux_decl_133 A = auxDef_12351 ι (x.aux_decl_133 A) :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by
    simp only [aux_sym_6440.aux_sym_7525, aux_eq_lem_8829]
    split_ifs <;> simp

theorem i_inf_eq_lem_22 {M : aux_sym_3844.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp only [AuxStruct26.Sub.aux_lem_486, aux_sym_3844.i_inf_eq_lem, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{u} R} {N : aux_sym_3844.{u} R} {x : ∀ i, (P i).F}

theorem aux_lem_5199 (hx : aux_sym_6440.AuxNs2532 𝒰 x) : aux_sym_6440.AuxNs2532 𝒰 fun i => auxDef_12351 ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [eq_of_nnreal_lem_298]
  refine (aux_sym_6440.dist_le_lem_85 _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).aux_decl_133 A)]

theorem AuxNs398.aux_eq_lem_6721 (U : AuxNs398 𝒰 P N) (hx : aux_sym_6440.AuxNs2532 𝒰 x) :
    auxDef_12351 ι (U.aux_decl_25 x) = (U.auxDef_7650 ι).aux_decl_25 fun i => auxDef_12351 ι (x i) :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by
    simp only [aux_sym_3844.AuxNs398.aux_decl_25, aux_eq_lem_8829, (U.auxDef_7650 Unit).aux_sym_3316 hx,
      (U.auxDef_7650 ι).aux_sym_3316 (aux_lem_5199 hx), i_inf_eq_lem_22, AuxNs398.aux_eq_lem_15061, ← U.aux_lem_21293]
end Pow

theorem AuxStruct334.dist_le_of_nnreal_lem_62 {M N : aux_sym_3844.{u} R} {d : AuxStruct334 M N} {V : M.F} {V' : N.F}
    (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 V) V') (aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 (d.aux_sym_4638 V) V' (d.aux_sym_4638 x))
    (aux_sym_4277 : ∀ x, aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 V) = aux_sym_6129 x V) (x y : M.F) (t : ℝ≥0) :
    dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have hb : ∀ z, d.aux_sym_4638 (z ⊞₂ t • V) = d.aux_sym_4638 z ⊞₂ t • d.aux_sym_4638 V := fun z => by
    rw [← d.eq_of_nnreal_lem_300]
    exact d.aux_eq_lem_15705 (by rw [d.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_4277])
  rw [← (aux_sym_2786.smul t).dist_lem_19 (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 x) t) (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 y) t), ← hb,
    ← hb]
  simpa using d.aux_lem_6366.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

theorem tendsto_nhds_lem_86 {M : aux_sym_3844.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  exact (tendsto_atTop_ciInf (dist_nnreal_lem_4 V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
    ).congr fun r => by rw [aux_sym_7494 x, aux_sym_7494 y]

private theorem aux_lem_3456 {I : Type} {𝒰 : Ultrafilter I} {M : aux_sym_3844.{u} R} (C : I → M.AuxNs3039)
    (x : M.F) : aux_sym_6440.AuxNs2532 𝒰 fun i => (C i).aux_decl_612 x :=
  aux_sym_6440.AuxNs2532.of_measure_eventually_lem (μ := x.aux_decl_3) (Eventually.of_forall fun i => by
    rw [← AuxNs3039.aux_eq_lem_12887]; exact AuxStruct334.aux_eq_lem_9047 _ x)

section Limit
variable {M N : aux_sym_3844.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.AuxNs3039}
  (U : AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (aux_sym_3679 : Tendsto (fun i => dist ((C i).aux_decl_612 V) ((C i).finsetDef_116 (v i))) 𝒰 (𝓝 0))
include aux_sym_3679

theorem aux_lem_19384 : aux_sym_6440.AuxNs2532 𝒰 fun i => (C i).finsetDef_116 (v i) :=
  (aux_lem_3456 C V).of_tendsto_nhds_lem_7 aux_sym_3679

theorem aux_lem_22617 : aux_sym_6440.AuxNs2532 𝒰 fun i => (C i).finsetDef_116 fun j => -v i j :=
  (aux_lem_19384 aux_sym_3679).aux_sym_2786 fun i => (C i).aux_lem_7923 (v i)

theorem AuxNs398.aux_eq_lem_12977 :
    (U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V = U.aux_decl_25 fun i => (C i).finsetDef_116 (v i) := by
  simpa only [U.aux_eq_lem_12887, AuxNs3039.aux_eq_lem_12887] using
    (U.auxDef_7650 Unit).eq_of_tendsto_nhds_lem_2 (aux_lem_3456 C V) aux_sym_3679

theorem AuxNs398.aux_lem_10930 (S : M.Sub ι) :
    aux_sym_6440.AuxNs6352 (auxDef_12351 ι ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V))
      (auxDef_12351 ι (U.aux_decl_25 fun i => (C i).finsetDef_116 fun j => -v i j))
      ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_8744 ι S) := by
  have h1 := aux_lem_19384 aux_sym_3679
  have h2 := aux_lem_22617 aux_sym_3679
  rw [U.aux_eq_lem_12977 aux_sym_3679, U.aux_eq_lem_6721 h1, U.aux_eq_lem_6721 h2, U.aux_eq_lem_4615]
  exact (U.auxDef_7650 ι).aux_lem_13742 (aux_lem_5199 h1) (aux_lem_5199 h2) fun i =>
    (C i).aux_lem_15398 (v i) S

theorem AuxNs398.aux_lem_3991 (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    AuxNs2751 (U.aux_sym_10573 fun i => (C i).aux_sym_10573) V (U.aux_decl_25 fun i => (C i).finsetDef_116 fun j => -v i j) := by
  have h1 := aux_lem_19384 aux_sym_3679
  have h2 := aux_lem_22617 aux_sym_3679
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V)
      (U.aux_decl_25 fun i => (C i).finsetDef_116 fun j => -v i j) := by
    rw [U.aux_eq_lem_12977 aux_sym_3679]
    exact (U.auxDef_7650 Unit).aux_lem_33044 h1 fun i => (C i).aux_lem_7923 (v i)
  have aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V)
      (U.aux_decl_25 fun i => (C i).finsetDef_116 fun j => -v i j) ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 x) :=
    fun x a => by
      rw [U.aux_eq_lem_12977 aux_sym_3679, AuxStruct334.aux_sym_1662, U.aux_eq_lem_4615]
      exact (U.auxDef_7650 Unit).aux_lem_13742 h1 h2 fun i => (C i).aux_lem_6707 (v i) (x.step a)
  have aux_sym_4277 : ∀ x, aux_sym_6129 ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 x)
      ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V) = aux_sym_6129 x V := fun x => by
    simp only [U.aux_eq_lem_12887, AuxNs3039.aux_eq_lem_12887]
    exact tendsto_nhds_unique ((U.auxDef_7650 Unit).tendsto_nhds_lem_260 (aux_lem_3456 C x) (aux_lem_3456 C V))
      (tendsto_const_nhds.congr fun i => ((C i).aux_eq_lem_13361 (hC i) x).symm)
  refine ⟨aux_sym_2786, aux_sym_10934, aux_sym_4277, fun x y => ?_⟩
  convert tendsto_nhds_lem_86 V x y using 2
  refine le_antisymm (le_ciInf fun t => AuxStruct334.dist_le_of_nnreal_lem_62 aux_sym_2786 aux_sym_10934 aux_sym_4277 x y t) ?_
  simp only [U.aux_eq_lem_12887, AuxNs3039.aux_eq_lem_12887]
  exact ge_of_tendsto ((U.auxDef_7650 Unit).tendsto_nhds_lem_268 (aux_lem_3456 C x) (aux_lem_3456 C y))
    (Eventually.of_forall fun i => (C i).dist_nnreal_le_lem_7 (hC i) x y)
end Limit

theorem filter_le_lem_5 (M : aux_sym_3844.{u} R) (V : M.F) {G : Type} [Group G] (a : AuxStruct247 G M)
    (hV : ∀ g, a.aux_sym_4638 g V = V) : ∃ (C : ℕ → M.AuxNs3039) (𝒰 : Ultrafilter ℕ) (N : aux_sym_3844.{u} R)
      (U : AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) N) (V' : N.F) (b : AuxStruct247 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AuxNs2751 (U.aux_sym_10573 fun i => (C i).aux_sym_10573) V V' ∧ (U.aux_sym_10573 fun i => (C i).aux_sym_10573).auxDef_12249 a b ∧
      (∀ g, b.aux_sym_4638 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_6440.AuxNs6352 (auxDef_12351 ι ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V))
        (auxDef_12351 ι V') ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_8744 ι S) := by
  choose C v hC h_step_42453 using fun n : ℕ =>
    dist_lt_lem_4 V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := aux_lem_18631 𝒰 (fun i => (C i).aux_sym_8744) M.aux_sym_127 fun i => (AuxStruct334.aux_sym_127 (C i).aux_sym_10573).le
  have aux_sym_3679 : Tendsto (fun i => dist ((C i).aux_decl_612 V) ((C i).finsetDef_116 (v i))) 𝒰 (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h_step_42453 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have aux_sym_10901 : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z : M.F => z.step t) (hV g)]
  choose aux_sym_1749 hbe hbl using fun i => (C i).aux_lem_23046 a (aux_sym_10901 i)
  obtain ⟨B, hB⟩ := U.aux_eq_lem_9003 aux_sym_1749
  refine ⟨C, 𝒰, N, U, U.aux_decl_25 fun i => (C i).finsetDef_116 fun j => -v i j, B, hC, hle,
    U.aux_lem_3991 aux_sym_3679 hC, U.aux_lem_6954 _ hbe hB, fun g => ?_, fun ι _ S => U.aux_lem_10930 aux_sym_3679 S⟩
  rw [U.aux_eq_lem_13758 (fun i => (aux_sym_1749 i).aux_lem_29522 g) (fun S => hB g Unit S) (aux_lem_22617 aux_sym_3679)]
  exact congrArg U.aux_decl_25 (funext fun i => (C i).aux_eq_lem_16090 (aux_sym_10901 i) (hbl i) g _)
end aux_sym_3844

end aux_sym_4249
