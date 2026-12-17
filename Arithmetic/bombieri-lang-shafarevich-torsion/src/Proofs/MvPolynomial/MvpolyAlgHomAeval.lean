import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq14
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq12
import Proofs.MvPolynomial.MvpolyIdealRingHomIff3
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.C
open MvPolynomial aux_sym_4033 aux_sym_7646.E aux_sym_7646.B Set

theorem aux_lem_27413 : AuxStruct259 → AuxStruct2 → auxDef_10461 := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D aux_sym_425 aux_sym_6690 aux_sym_4243 m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D aux_sym_425 aux_sym_6690 aux_sym_4243
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 aux_sym_6690.1.1
  have aux_sym_5889 : ∀ (f : aux_sym_123 N k) m, homogeneousComponent m f ∈ aux_decl_279 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => aux_sym_6690.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : aux_sym_123 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ aux_decl_279 (gen G) := fun f => (aux_sym_8878.aux_sym_256 f).trans
    ⟨fun q => (congrArg (· ∈ aux_decl_279 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (aux_sym_5889 f m).2 (q m)),
      fun q m => (aux_sym_5889 f m).1 (((o.gen N k J G).2.1 (fun _ => d) aux_sym_425.1).2.1 f q m)⟩
  have on : aux_sym_7508 (gen G) (algebraMap k R) x := (o.fld_2073 N d k R J G x aux_sym_425.1 aux_sym_6690).1.1
  have va : ∀ f ∈ aux_decl_279 (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := aux_sym_425.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    AuxNs222.aux_sym_4531 (M := fun a => aeval x (aux_sym_14 G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((aux_sym_6404.aux_sym_7754 o aux_sym_425.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [aux_sym_229, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := AuxNs222.aux_sym_138 (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (AuxNs222.aux_sym_216 o.toAuxStruct3 aux_sym_425.2.1 (aux_sym_8878.top aux_sym_6690.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine AuxNs222.aux_decl_425 o.aux_sym_7269 aux_sym_4243 m0 (fun i => (r₃ m (g i)).2 fun O l c aux_sym_7136 n1 q => ?_) a b
  rw [AuxNs222.aux_decl_124 n1 e, ← hg i (l, c)]
  exact AuxNs222.aux_sym_208 (hh i (l, c)).1 aux_sym_7136 q
end aux_sym_7646.C
