module

public import Proofs.Submodule.FinrankSubmoduleLinearMapEq3

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem eventually_filter_eq_of_subgroup_lem {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, AuxStruct247 (H i) (P i)) : ∃ (B : aux_sym_3844.AuxStruct247 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.aux_lem_23046 fun i => ⟨(b i).toAuxStruct247, (b i).aux_sym_6360⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 S
    rw [hB, hB]
    exact U.aux_eq_lem_16480 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.aux_sym_6360 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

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
    Ω.a.aux_sym_4638 g (U.aux_decl_25 fun n => (c n).aux_sym_4638 (x n) ⊞₂ V' n) = U.aux_decl_25 fun n => (c n).aux_sym_4638 (O.a.aux_sym_4638 g (x n)) ⊞₂ V' n

variable {O : AuxNs12 K (AuxNs6406 p)} {Q : AuxNs6656 O.a}
private theorem aux_sym_3399 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem aux_lem_713 (hQ : Q.AuxNs3832) : Nonempty (AuxStruct14 O Q) := by
  choose O' c V' aux_sym_6637 fix using fun n => aux_eq_lem_10699 (O.aux_sym_81 (aux_sym_472 (A p n)).subtype) (aux_decl_350 Q (A p n))
    fun g => (eq_of_zmod_lem_40 hQ g.1 _).trans (congrArg _ (aux_eq_lem_10433 g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := eventually_filter_eq_of_subgroup_lem U _ (fun g => aux_sym_3399 (eventually_filter_mem_lem_10 g)) fun n => (O' n).a
  have aux_sym_2144 : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).aux_sym_8744 ι S) = (c n).aux_sym_8744 ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).aux_sym_2144 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).aux_sym_8744 ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toAuxStruct334
    V' := V'
    aux_sym_6637 := aux_sym_6637
    Ω := ⟨Ω, ⟨B.toAuxStruct247, B.aux_sym_6360⟩, (U.aux_sym_10573 fun n => (c n).toAuxStruct334).aux_sym_127.trans O.one⟩
    U := U
    aux_sym_2144 := fun g ι _ S => ((hB g ι _).trans (U.aux_eq_lem_16480 ((aux_sym_2144 g).mono fun n hn => hn ι S))).symm
    fld_1213 := fun g x hx => ?_ }⟩
  refine (U.aux_eq_lem_13758 (b := B) (fun n => (O' n).a.aux_sym_6360 (π g n)) (hB g Unit) hx).trans ?_
  refine (U.auxDef_7650 Unit).eq_of_eventually_lem_4 ((aux_sym_2144 g).mono fun n hn => ?_)
  rw [aux_sym_3844.aux_sym_1736]
  exact congrArg₂ _ (aux_sym_6440.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace AuxStruct14
variable (T : AuxStruct14 O Q)
def d : AuxNs1852 O.a T.Ω.a := ⟨T.U.aux_sym_10573 T.c, T.aux_sym_2144⟩
def low (φ : AuxNs781 p) (n : ℕ) : (T.N n).F := (T.c n).aux_sym_4638 (aux_decl_350 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : AuxNs781 p) : T.Ω.M.F := T.U.aux_decl_25 (T.low φ)

theorem aux_eq_lem_16443 (x : O.M.F) : T.d.aux_sym_4638 x = T.U.aux_decl_25 fun n => (T.c n).aux_sym_4638 x := T.U.aux_eq_lem_12887 T.c x
private theorem eq_zero_of_eventually_filter_lem {x y : ∀ n, (T.N n).F} (hx : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) x) (hy : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, aux_sym_6129 (x n) (y n) = 0) : aux_sym_6129 (T.U.aux_decl_25 x) (T.U.aux_decl_25 y) = 0 :=
  tendsto_nhds_unique ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 hx hy) (tendsto_const_nhds.congr' (aux_sym_3399 (h.mono fun _ => .symm)))

variable (hQ : Q.AuxNs3832) {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
include hQ
theorem aux_lem_2498 (h : φ u ≠ 0) : ∀ᶠ n in atTop, aux_sym_6440.aux_sym_9799 ((T.c n).aux_sym_4638 (Q.F u)) (T.low φ n) :=
  (eventually_filter_mem_lem_8 u).mono fun n hn => Top.aux_lem_2498 hQ (T.aux_sym_6637 n) hn h
theorem aux_lem_11681 (h : φ ≠ 0) : aux_sym_6440.AuxNs2532 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .of_measure_eventually_lem (aux_sym_3399 ((T.aux_lem_2498 hQ hu).mono fun n hn => by rw [hn.aux_decl_3, aux_eq_lem_8936]))
theorem aux_sym_2786 (h : φ u ≠ 0) : aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 (Q.F u)) (T.H φ) := by
  have aux_sym_6996 := T.aux_lem_11681 hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [aux_sym_6440.aux_sym_9799, aux_eq_lem_16443, H, ← ((T.U.auxDef_7650 Unit).aux_eq_lem_11431 (aux_sym_3844.AuxNs398.aux_lem_33129 T.c _) aux_sym_6996).2,
    (T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (y := fun _ => aux_sym_6440.const 0) (aux_sym_3399 (T.aux_lem_2498 hQ h)),
    ((T.U.auxDef_7650 Unit).aux_lem_315 0).2, aux_sym_6440.aux_eq_lem_274]
theorem aux_eq_zero_lem_315 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (T.d.aux_sym_4638 (Q.F u)) (T.d.aux_sym_4638 (Q.F v)) = 0 ∧ aux_sym_6129 (T.d.aux_sym_4638 (Q.F u)) (T.H ψ) = 0 := by
  have level := ((eventually_filter_mem_lem_8 u).and (eventually_filter_mem_lem_8 v)).mono fun n hn =>
    Top.aux_eq_zero_lem_315 hQ (T.aux_sym_6637 n) hn.1 hn.2 u0 h₀ h₁
  rw [aux_eq_lem_16443, aux_eq_lem_16443]
  exact ⟨T.eq_zero_of_eventually_filter_lem (aux_sym_3844.AuxNs398.aux_lem_33129 T.c _) (aux_sym_3844.AuxNs398.aux_lem_33129 T.c _) (level.mono fun _ => And.left),
    T.eq_zero_of_eventually_filter_lem (aux_sym_3844.AuxNs398.aux_lem_33129 T.c _) (T.aux_lem_11681 hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem linear_map_eq_zero_lem_3 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : aux_sym_6129 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.aux_decl_25 fun n => (T.c n).aux_sym_4638 (aux_decl_350 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((eventually_filter_mem_lem_8 u).and (eventually_filter_mem_lem_8 v)).mono fun n hn =>
    Top.linear_map_eq_zero_lem_3 hQ (T.aux_sym_6637 n) hn.1 hn.2 hφ h₀ h₁
  have aux_sym_6996 := T.aux_lem_11681 hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have h_step_8518 := T.aux_lem_11681 hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.eq_zero_of_eventually_filter_lem aux_sym_6996 h_step_8518 (level.mono fun _ => And.left), ((T.U.auxDef_7650 Unit).aux_eq_lem_11431 aux_sym_6996 h_step_8518).2.symm.trans
    ((T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (aux_sym_3399 (level.mono fun _ => And.right)))⟩
theorem aux_eq_lem_7131 (g : AuxNs6406 p) (h : φ ≠ 0) : T.Ω.a.aux_sym_4638 g (T.H φ) = T.H (aux_decl_593 g φ) := by
  refine (T.fld_1213 g _ (T.aux_lem_11681 hQ h)).trans ((T.U.auxDef_7650 Unit).eq_of_eventually_lem_4 (aux_sym_3399 ?_))
  filter_upwards [eventually_filter_mem_lem_10 g] with n hn
  rw [eq_of_zmod_lem_40 hQ, aux_lem_903 hn, low]
theorem aux_eq_lem_7969 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.aux_sym_4638 (Q.F u ⊞₂ Q.F v) = T.d.aux_sym_4638 (Q.F u) ⊞₂ T.d.aux_sym_4638 (Q.F v) :=
  aux_eq_lem_12456 _ ((T.aux_eq_zero_lem_315 hQ u0 h₀ h₁).1.trans_le (aux_le_lem_4882 Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem aux_lem_17845 : AuxNs3814 T.Ω.a (fun v => T.d.aux_sym_4638 (Q.F v)) T.H where
  fld_196 g v aux_sym_6589 := by rw [← T.d.aux_eq_lem_14431, Q.fld_196 g v aux_sym_6589]
  fld_2958 g φ hφ := T.aux_eq_lem_7131 hQ g hφ.1
  aux_sym_3689 c v hc := by rw [Q.aux_sym_3689 c v hc]
  aux_sym_6056 c φ hc := congrArg T.U.aux_decl_25 (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (aux_eq_lem_5575 _ _).trans Q.mean
  aux_sym_2786 := T.aux_sym_2786 hQ (by simp)
  aux_sym_4337 := (T.aux_eq_zero_lem_315 hQ (ψ := finsuppDef_53 p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp)).1
  fld_2261 := (T.aux_eq_zero_lem_315 hQ (v := e p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp)).2
  fld_1046 := (T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  aux_sym_4246 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
    rw [← T.aux_eq_lem_7969 hQ (ψ := finsuppDef_53 p 1 - finsuppDef_53 p 0) ne (by simp) (by simp),
      ← T.aux_eq_lem_7969 hQ (ψ := finsuppDef_53 p 1) (aux_ne_zero_lem_5 0) (by simp) (by simp), Q.aux_sym_4246]
  fld_2887 := by
    rw [(T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.linear_map_eq_zero_lem_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.aux_decl_25 (funext fun n => congrArg (fun B => (T.c n).aux_sym_4638 (aux_decl_350 Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem aux_sym_10934 {n n' : O.M.F} (ho : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ i, aux_sym_6440.AuxNs5301 n n' (Q.F (e p i))) :
    aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') ∧ ∀ i, aux_sym_6440.AuxNs5301 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') (T.H (finsuppDef_53 p i)) := by
  have level := fun i m => aux_lem_15545 (T.aux_sym_6637 m) ho (of_finset_lem_302 hQ ho hk _)
    (linear_map_eq_of_finset_lem (p := p) (Finset.range m) i ▸ of_finset_lem_302 hQ ho hk _)
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (T.d.aux_sym_4638 n) (T.d.aux_sym_4638 n') := T.U.aux_lem_2215 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨aux_sym_2786, fun i => (aux_sym_2786.aux_sym_6701 _).2 ?_⟩
  have aux_sym_6996 := T.aux_lem_11681 hQ (aux_lem_23404 i).1
  have lim := ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 aux_sym_6996 (aux_sym_3844.AuxNs398.aux_lem_33129 T.c n)).add
    ((T.U.auxDef_7650 Unit).tendsto_nhds_lem_260 aux_sym_6996 (aux_sym_3844.AuxNs398.aux_lem_33129 T.c n'))
  rw [aux_eq_lem_16443, aux_eq_lem_16443]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.aux_sym_6701 _).1 (level i m).2).symm)
end AuxStruct14

theorem aux_ne_zero_lem_1064 (O : AuxNs12 K (AuxNs6406 p)) (Q : AuxNs6656 O.a) (hQ : Q.AuxNs3832) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (P : AuxNs112 O'.a), (∀ v ≠ 0, P.F v = d.aux_sym_4638 (Q.F v)) ∧
      ∀ G : AuxNs112 O.a, Q.AuxNs5286 G → ∃ G' : AuxNs112 O'.a, d.aux_sym_9908 G G' ∧ AuxNs112.AuxNs415 G' P := by
  obtain ⟨T⟩ := aux_lem_713 hQ
  refine ⟨T.Ω, T.d, (T.aux_lem_17845 hQ).aux_sym_7810, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨aux_sym_2786, aux_sym_4773⟩ := T.aux_sym_10934 hQ G.aux_sym_2786 (aux_lem_14001 hG)
  have h_step_10107 := fun i => (aux_eq_lem_854 T.d.toAuxStruct334 aux_sym_2786 (aux_lem_14001 hG i)).1
  exact ⟨G.map T.d aux_sym_2786, AuxNs112.aux_lem_25474 T.d aux_sym_2786, AuxNs112.AuxNs415.symm ⟨h_step_10107 0, aux_sym_4773 0, h_step_10107 1, aux_sym_4773 1⟩⟩

end aux_sym_4249.aux_sym_1256.Top
