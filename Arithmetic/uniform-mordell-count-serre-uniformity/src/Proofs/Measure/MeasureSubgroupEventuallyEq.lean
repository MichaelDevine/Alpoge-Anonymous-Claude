module

public import Proofs.Measure.MeasureMatrixSubgroup2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1069
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem aux_lem_29859 {N : I → aux_sym_3844.{0} K} {Ω : aux_sym_3844.{0} K} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.aux_eq_lem_11439 h
  rw [← cls, ← cls]
  exact V.aux_eq_lem_16480 e

structure AuxNs3207 (𝒰 : Ultrafilter I) (O : I → AuxNs12 K G) (P : AuxNs12 K G) extends AuxStruct134 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem aux_exists_lem_556 (𝒰 : Ultrafilter I) (O : I → AuxNs12 K G) : ∃ P, Nonempty (AuxNs3207 𝒰 O P) := by
  have one : ∀ i, (O i).M.aux_sym_127 = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_164 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.aux_lem_23046 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.aux_sym_127 one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem aux_lem_131 {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace AuxNs3207
variable {O : I → AuxNs12 K G} {P : AuxNs12 K G} (U : AuxNs3207 𝒰 O P)

theorem aux_eq_lem_16480 {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := aux_lem_29859 U.toAuxStruct134 (fun i => (O i).one) e

theorem aux_eq_lem_1880 {Q : AuxNs12 K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := aux_lem_131 (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem aux_eq_lem_3842 {Q : AuxNs12 K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, AuxNs1852 Q.a (O i).a) :
    ∃ D : AuxNs1852 Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).aux_sym_4638 x) →
      AuxNs458 𝒰 y ∧ D.aux_sym_4638 x = U.lim y := by
  obtain ⟨D, aux_sym_8744, aux_sym_4638⟩ := U.toAuxStruct134.aux_eq_lem_3795 (fun i => (O i).one) s hs fun i hi => (d i hi).toAuxStruct334
  exact ⟨⟨D, fun g ι _ => U.aux_eq_lem_1880 (fun i hi => (d i hi).aux_sym_8744 ι) (D.aux_sym_8744 ι) (aux_sym_8744 ι) g
    fun i hi => (d i hi).aux_sym_2144 g ι⟩, aux_sym_4638⟩
end AuxNs3207

theorem aux_eq_lem_1164 {M Ω : aux_sym_3844.{0} K} {N : I → aux_sym_3844.{0} K} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toAuxStruct26.Hom (N i).toAuxStruct26)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N i) ((φ i hi).app ι S) = aux_sym_3844.aux_sym_6360 S) :
    ∃ (Φ : M.toAuxStruct26.Hom Ω.toAuxStruct26) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := Ω) (Φ.app ι S) = aux_sym_3844.aux_sym_6360 S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = aux_sym_3844.aux_decl_926 (φ i hi) (hφ i hi Unit) x) →
        AuxNs458 𝒰 y ∧ aux_sym_3844.aux_decl_926 Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.aux_lem_83 h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have aux_sym_10867 : AuxNs458 𝒰 y := aux_sym_6440.AuxNs2532.of_measure_eventually_lem (μ := x.aux_decl_3) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, aux_sym_3844.aux_eq_lem_3425])
  refine ⟨aux_sym_10867, aux_sym_6440.ext (funext fun t => ?_)⟩
  rw [U.aux_sym_3316 y aux_sym_10867, aux_sym_6440.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem AuxNs3207.aux_eq_lem_1930 {O : I → AuxNs12 K G} {P Q : AuxNs12 K G} (U : AuxNs3207 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, AuxNs651 Q.a (O i).a) : ∃ J : AuxNs651 Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).aux_sym_4638 x) →
        AuxNs458 𝒰 y ∧ J.aux_sym_4638 x = U.lim y := by
  obtain ⟨Φ, aux_sym_6360, app, aux_sym_4638⟩ := aux_eq_lem_1164 U.toAuxStruct134 (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).aux_sym_6360
  exact ⟨⟨Φ, aux_sym_6360, fun g ι _ => U.aux_eq_lem_1880 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).aux_sym_2144 g ι⟩, app, aux_sym_4638⟩

theorem aux_lem_2244 {O P : AuxNs12 K G} (U : AuxNs3207 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : AuxNs651 O.a (P.a.comp ρ), ∀ x, AuxNs458 𝒰 (N := fun _ => O.M) (fun n => O.a.aux_sym_4638 (c n) x) ∧
      j.aux_sym_4638 x = U.lim fun n => O.a.aux_sym_4638 (c n) x := by
  obtain ⟨Φ, aux_sym_6360, app, aux_sym_4638⟩ := aux_eq_lem_1164 U.toAuxStruct134 (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.aux_sym_6360 (c n)
  refine ⟨⟨Φ, aux_sym_6360, fun g ι _ A => ?_⟩, fun x => aux_sym_4638 x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.aux_eq_lem_16480 ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end aux_sym_4249.aux_sym_1256.AuxNs1069
