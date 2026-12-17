module

public import Proofs.Submodule.FinrankSubmoduleLinearMapEq12

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem eventually_filter_eq_of_subgroup_lem {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K}
    (U : aux_sym_3844.AuxNs398 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, AuxStruct247 (H i) (P i)) : ∃ (B : aux_sym_3844.AuxStruct247 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.aux_lem_23046 fun i => (⟨(b i).toAuxStruct247, (b i).aux_sym_6360⟩ : aux_sym_3844.AuxStruct247 (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.aux_sym_6360 (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A <;>
    simp only [hb']
  · exact U.aux_eq_lem_16480 ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.aux_eq_lem_16480 (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure AuxStruct14 (O : AuxNs12 K (AuxNs6406 p)) (Q : AuxNs6656 O.a) where
  N : ℕ → aux_sym_3844.{0} K
  c : ∀ n, aux_sym_3844.AuxStruct334 O.M (N n)
  V' : ∀ n, (N n).F
  aux_sym_6637 : ∀ n, aux_sym_3844.AuxNs2751 (c n) (aux_decl_350 Q (A p n)) (V' n)
  Ω : AuxNs12 K (AuxNs6406 p)
  U : aux_sym_3844.AuxNs398 (hyperfilter ℕ) N Ω.M
  aux_sym_2144 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.aux_sym_10573 c).aux_sym_8744 ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.aux_sym_10573 c).aux_sym_8744 ι S)
  fld_1213 : ∀ g (x : ℕ → O.M.F), (aux_sym_6440.AuxNs2532 (hyperfilter ℕ) fun n => (c n).aux_sym_4638 (x n) ⊞₂ V' n) →
    Ω.a.aux_sym_4638 g (U.aux_decl_25 fun n => (c n).aux_sym_4638 (x n) ⊞₂ V' n) =
      U.aux_decl_25 fun n => (c n).aux_sym_4638 (O.a.aux_sym_4638 g (x n)) ⊞₂ V' n

variable {O : AuxNs12 K (AuxNs6406 p)} {Q : AuxNs6656 O.a}
private theorem aux_sym_3399 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem aux_lem_713 (hQ : Q.AuxNs3832) : Nonempty (AuxStruct14 O Q) := by
  let a : ∀ n, AuxStruct247 (aux_sym_472 (A p n)) O.M := fun n => O.a.comp (aux_sym_472 (A p n)).subtype
  have fix : ∀ n (g : aux_sym_472 (A p n)), (a n).aux_sym_4638 g (aux_decl_350 Q (A p n)) = aux_decl_350 Q (A p n) := fun n g => by
    rw [AuxStruct247.aux_eq_lem_15653, eq_of_zmod_lem_40 hQ]
    exact congrArg (aux_decl_350 Q) (aux_eq_lem_10433 g.2)
  choose N c V' b hc using fun n =>
    aux_sym_3844.aux_eq_lem_1427 O.M (aux_decl_350 Q (A p n)) ⟨(a n).toAuxStruct247, (a n).aux_sym_6360⟩ (fix n)
  have mass : ∀ n, (N n).aux_sym_127 = 1 := fun n => (aux_eq_lem_13353 (c n)).trans O.one
  obtain ⟨h_step_24013, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := eventually_filter_eq_of_subgroup_lem U (fun n => aux_sym_472 (A p n))
    (fun g => aux_sym_3399 (eventually_filter_mem_lem_10 g)) fun n => ⟨(b n).toAuxStruct247, (b n).aux_sym_6360⟩
  have one : h_step_24013.aux_sym_127 = 1 :=
    tendsto_nhds_unique U.tendsto_nhds_lem_223 (tendsto_const_nhds.congr fun n => (mass n).symm)
  let aux_sym_1749 : ∀ n, AuxStruct247 (aux_sym_472 (A p n)) (N n) := fun n => ⟨(b n).toAuxStruct247, (b n).aux_sym_6360⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨h_step_24013, ⟨B.toAuxStruct247, B.aux_sym_6360⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.aux_sym_205 (fun n => (c n).aux_sym_8744 ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.aux_sym_205 fun n => (c n).aux_sym_8744 ι S)
    rw [hB]
    exact U.aux_eq_lem_16480 ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).aux_sym_8744 ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.aux_eq_lem_13758 (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).aux_lem_29522 _)
      (hB g Unit) hx).trans ((U.auxDef_7650 Unit).eq_of_eventually_lem_4 ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).aux_sym_4638 (O.a.aux_sym_4638 g' (x n))) hn.symm).trans
      (AuxNs1852.aux_eq_lem_14431 (a := a n) (b := aux_sym_1749 n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).aux_sym_4638 (π g n) ((c n).aux_sym_4638 (x n) ⊞₂ V' n) = _
    rw [aux_sym_3844.AuxStruct247.aux_eq_lem_15705, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace AuxStruct14
variable (T : AuxStruct14 O Q)
def d : AuxNs1852 O.a T.Ω.a := ⟨T.U.aux_sym_10573 T.c, T.aux_sym_2144⟩
def low (φ : AuxNs781 p) (n : ℕ) : (T.N n).F := (T.c n).aux_sym_4638 (aux_decl_350 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : AuxNs781 p) : T.Ω.M.F := T.U.aux_decl_25 (T.low φ)
theorem aux_eq_lem_16443 (x : O.M.F) : T.d.aux_sym_4638 x = T.U.aux_decl_25 fun n => (T.c n).aux_sym_4638 x := T.U.aux_eq_lem_12887 T.c x
private theorem aux_lem_3591 (x : O.M.F) : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) fun n => (T.c n).aux_sym_4638 x :=
  aux_sym_3844.AuxNs398.aux_lem_33129 T.c x
private theorem eq_zero_of_eventually_filter_lem {x y : ∀ n, (T.N n).F} (hx : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) x)
    (hy : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, aux_sym_6129 (x n) (y n) = 0) :
    aux_sym_6129 (T.U.aux_decl_25 x) (T.U.aux_decl_25 y) = 0 :=
  tendsto_nhds_unique ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 hx hy)
    (tendsto_const_nhds.congr' ((aux_sym_3399 h).mono fun _ e => e.symm))
variable (hQ : Q.AuxNs3832) {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
include hQ
theorem aux_lem_2498 (h : φ u ≠ 0) : ∀ᶠ n in atTop, aux_sym_6440.aux_sym_9799 ((T.c n).aux_sym_4638 (Q.F u)) (T.low φ n) :=
  (eventually_filter_mem_lem_8 u).mono fun n hn => Top.aux_lem_2498 hQ (T.aux_sym_6637 n) hn h
theorem aux_lem_11681 (h : φ ≠ 0) : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .of_measure_eventually_lem (μ := (Q.F u).aux_decl_3.map Neg.neg) (aux_sym_3399 ((T.aux_lem_2498 hQ hu).mono fun n hn => ?_))
  rw [hn.aux_decl_3, (T.c n).aux_eq_lem_9047]
theorem aux_sym_2786 (h : φ u ≠ 0) : aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [aux_sym_6440.aux_sym_9799, T.aux_eq_lem_16443, H, ← ((T.U.auxDef_7650 Unit).aux_eq_lem_11431 (aux_lem_3591 T _) (T.aux_lem_11681 hQ hφ)).2,
    (T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (y := fun _ => aux_sym_6440.const 0) (aux_sym_3399 (T.aux_lem_2498 hQ h)),
    ((T.U.auxDef_7650 Unit).aux_lem_315 0).2, aux_sym_6440.aux_eq_lem_274]
theorem aux_eq_zero_lem_315 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (T.d.aux_sym_4638 (Q.F u)) (T.d.aux_sym_4638 (Q.F v)) = 0 ∧ aux_sym_6129 (T.d.aux_sym_4638 (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_filter_mem_lem_8 u).and (eventually_filter_mem_lem_8 v)).mono fun n hn =>
    Top.aux_eq_zero_lem_315 hQ (T.aux_sym_6637 n) hn.1 hn.2 u0 h₀ h₁
  simp only [aux_eq_lem_16443]
  exact ⟨eq_zero_of_eventually_filter_lem T (aux_lem_3591 T _) (aux_lem_3591 T _) (ev.mono fun _ h => h.1),
    eq_zero_of_eventually_filter_lem T (aux_lem_3591 T _) (T.aux_lem_11681 hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem linear_map_eq_zero_lem_3 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.aux_decl_25 fun n =>
        (T.c n).aux_sym_4638 (aux_decl_350 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have h_step_33859 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have h_step_50873 : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_filter_mem_lem_8 u).and (eventually_filter_mem_lem_8 v)).mono fun n hn =>
    Top.linear_map_eq_zero_lem_3 hQ (T.aux_sym_6637 n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨eq_zero_of_eventually_filter_lem T (T.aux_lem_11681 hQ h_step_33859) (T.aux_lem_11681 hQ h_step_50873) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.auxDef_7650 Unit).aux_eq_lem_11431 (T.aux_lem_11681 hQ h_step_33859) (T.aux_lem_11681 hQ h_step_50873)).2]
  exact (T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (aux_sym_3399 (ev.mono fun _ h => h.2))
theorem aux_eq_lem_7131 (g : AuxNs6406 p) (h : φ ≠ 0) : T.Ω.a.aux_sym_4638 g (T.H φ) = T.H (aux_decl_593 g φ) := by
  refine (T.fld_1213 g (fun n => aux_decl_350 Q (A p n ⊓ LinearMap.ker φ)) (T.aux_lem_11681 hQ h)).trans ?_
  refine (T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (aux_sym_3399 ((eventually_filter_mem_lem_10 g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [eq_of_zmod_lem_40 hQ, aux_lem_903 hn]
theorem aux_eq_lem_7969 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.aux_sym_4638 (Q.F u ⊞₂ Q.F v) = T.d.aux_sym_4638 (Q.F u) ⊞₂ T.d.aux_sym_4638 (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ aux_sym_215 v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with aux_sym_6612 | e
    exacts [u0 (by rw [aux_sym_6612, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).aux_sym_4638 (Q.F u ⊞₂ Q.F v) = (T.c n).aux_sym_4638 (Q.F u) ⊞₂ (T.c n).aux_sym_4638 (Q.F v) := fun n hn => by
    refine aux_sym_6440.eq_of_dist_lem_11 _ _ _ ((T.aux_sym_6637 n).aux_sym_6944 ?_)
    have aux_sym_6786 : aux_sym_215 u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have aux_sym_8367 : aux_sym_215 v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← aux_eq_lem_9481 hQ v0, ← eq_of_zmod_lem_336 hQ out, ← aux_eq_lem_9481 hQ u0, aux_sym_876,
      finrank_zmod_eq_lem_4 hQ (sup_le aux_sym_6786 aux_sym_8367), aux_sym_876, finrank_zmod_eq_lem_4 hQ aux_sym_6786, aux_sym_876, finrank_zmod_eq_lem_4 hQ aux_sym_8367,
      finrank_zmod_eq_lem_7 out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [aux_eq_lem_16443]
  rw [← ((T.U.auxDef_7650 Unit).aux_eq_lem_11431 (aux_lem_3591 T _) (aux_lem_3591 T _)).2]
  exact (T.U.auxDef_7650 Unit).eq_of_eventually_lem_4
    (aux_sym_3399 (((eventually_filter_mem_lem_8 u).and (eventually_filter_mem_lem_8 v)).mono step))
theorem aux_lem_17845 : AuxNs3814 T.Ω.a (fun v => T.d.aux_sym_4638 (Q.F v)) T.H where
  fld_196 g v aux_sym_6589 := by simp only [← T.d.aux_eq_lem_14431, Q.fld_196 g v aux_sym_6589]
  fld_2958 g φ hφ := T.aux_eq_lem_7131 hQ g hφ.1
  aux_sym_3689 c d hc := by simp only [Q.aux_sym_3689 c d hc]
  aux_sym_6056 c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (aux_eq_lem_5575 (d := T.d.toAuxStruct334) (Q.F (e p 0))).trans Q.mean
  aux_sym_2786 := T.aux_sym_2786 hQ (by simp)
  aux_sym_4337 := (T.aux_eq_zero_lem_315 hQ (ψ := finsuppDef_53 p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp)).1
  fld_2261 := (T.aux_eq_zero_lem_315 hQ (v := e p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp)).2
  fld_1046 := (T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  aux_sym_4246 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
    beta_reduce
    rw [← T.aux_eq_lem_7969 hQ (ψ := finsuppDef_53 p 1 - finsuppDef_53 p 0) ne (by simp) (by simp),
      ← T.aux_eq_lem_7969 hQ (ψ := finsuppDef_53 p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp), Q.aux_sym_4246]
  fld_2887 := by
    have k : LinearMap.ker (finsuppDef_53 p 1) ⊓ LinearMap.ker (finsuppDef_53 p 0 + finsuppDef_53 p 1) =
        LinearMap.ker (finsuppDef_53 p 1) ⊓ LinearMap.ker (finsuppDef_53 p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, aux_eq_lem_7351]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (φ := finsuppDef_53 p 0 + finsuppDef_53 p 1) (by simp) (by simp)
      (by simp)).2, (T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem aux_sym_10934 {n n' : O.M.F} (ho : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ i, aux_sym_6440.AuxNs5301 n n' (Q.F (e p i))) :
    aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') ∧
      ∀ i, aux_sym_6440.AuxNs5301 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') (T.H (finsuppDef_53 p i)) := by
  have h_step_50437 : ∀ i m, aux_sym_6440.aux_sym_9799 ((T.c m).aux_sym_4638 n) ((T.c m).aux_sym_4638 n') ∧
      aux_sym_6440.AuxNs5301 ((T.c m).aux_sym_4638 n) ((T.c m).aux_sym_4638 n') (T.low (finsuppDef_53 p i) m) := fun i m =>
    aux_lem_15545 (T.aux_sym_6637 m) ho (of_finset_lem_302 hQ ho hk _)
      (by rw [linear_map_eq_of_finset_lem]; exact of_finset_lem_302 hQ ho hk _)
  have o : aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') := T.U.aux_lem_2215 T.c (.of_forall fun m => (h_step_50437 0 m).1)
  refine ⟨o, fun i => (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 ?_⟩
  have hi : finsuppDef_53 p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 (T.aux_lem_11681 hQ hi) (aux_lem_3591 T n)).add
    ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 (T.aux_lem_11681 hQ hi) (aux_lem_3591 T n'))
  rw [aux_eq_lem_16443, aux_eq_lem_16443]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((h_step_50437 i m).1.aux_sym_6701 _).1 (h_step_50437 i m).2).symm)

end AuxStruct14

theorem aux_ne_zero_lem_1064 (O : AuxNs12 K (AuxNs6406 p)) (Q : AuxNs6656 O.a) (hQ : Q.AuxNs3832) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (P : AuxNs112 O'.a),
      (∀ v ≠ 0, P.F v = d.aux_sym_4638 (Q.F v)) ∧
      ∀ G : AuxNs112 O.a, Q.AuxNs5286 G →
        ∃ G' : AuxNs112 O'.a, d.aux_sym_9908 G G' ∧ AuxNs112.AuxNs415 G' P := by
  obtain ⟨T⟩ := aux_lem_713 (O := O) hQ
  refine ⟨T.Ω, T.d, (T.aux_lem_17845 hQ).aux_sym_7810, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.aux_sym_10934 hQ G.aux_sym_2786 (aux_lem_14001 hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, AuxNs112.AuxNs415.symm
    ⟨(aux_eq_lem_854 (d := T.d.toAuxStruct334) o (aux_lem_14001 hG 0)).1, hk 0,
      (aux_eq_lem_854 (d := T.d.toAuxStruct334) o (aux_lem_14001 hG 1)).1, hk 1⟩⟩
