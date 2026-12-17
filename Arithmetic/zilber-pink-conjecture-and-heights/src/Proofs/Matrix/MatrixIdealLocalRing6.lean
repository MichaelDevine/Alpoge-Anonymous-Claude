import Proofs.Matrix.MatrixIdealLocalRing4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixIdealRingHom23
import Proofs.Matrix.MatrixIdealLocalRingLt
import Proofs.Matrix.MatrixIdealRingHom5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L : ℕ} {a : aux_sym_9729 e L} {A : Type} [CommRing A] {U : aux_sym_1547 e}
theorem aux_lem_14530 (w : auxDef_6781) : X.AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) X.AuxStruct224 := X.aux_lem_14530 aux_sym_6671.aux_sym_6522.aux_lem_25129 aux_sym_6671.aux_sym_6522.aux_lem_19089 aux_sym_6671.aux_sym_6522.aux_lem_1726 aux_sym_6671.aux_sym_6522.aux_lem_3331 w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem aux_lem_20890 (aux_sym_7314 : auxDef_6781) (el : aux_sym_8539) (aux_sym_10091 : aux_sym_8415) (eps : ringHomSumDef) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_7858 : mvpolyDetRingHomDef) (inc : idealRingHomSubringDef_4) (aux_sym_5134 : ringHomDef_80) (aux_sym_6274 : ringHomDef_56) : ringHomDef_182 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  ((aux_lem_14530 aux_sym_7314).aux_decl_400 ((X.aux_exists_lem_541 inc).aux_decl_400 ((X.aux_exists_lem_541 aux_sym_5134).aux_decl_400 (X.aux_exists_lem_541 aux_sym_6274)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, aux_sym_5134⟩, _, aux_sym_6274⟩ M aux_sym_3979 a ha => by
  classical
  have w := aux_sym_8840 aux_sym_7314 e.toLoc
  obtain ⟨-, -, aux_sym_1632, -, aux_sym_8152, -, aux_sym_6786, -⟩ := aux_sym_7314.2 p e.toLoc
  obtain ⟨B, y, aux_sym_6810, b⟩ := aux_sym_151 (W := e.W) aux_sym_10091 w.1 ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369
  obtain ⟨n, ε, z, h⟩ := aux_sym_2745 w e1 e2 aux_sym_7858 B
  have aux_sym_5336 : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (aux_sym_6695 p A) A → aux_sym_10149 A → ∀ c ∈ aux_sym_9807 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (aux_sym_357 h.1 q v).elim fun i t => ⟨_, (h.at t (aux_sym_65 ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => aux_sym_5336 _ _ x aux_sym_1632.2 aux_lem_31796 c k, fun A _ j x P q => aux_sym_5336 A j x P.2 (aux_lem_7730 P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.aux_sym_7508 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (aux_sym_6810 i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨h_step_30717, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact aux_lem_12328 ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((aux_lem_31796.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.aux_sym_4775 v).trans j).trans (aux_decl_349 (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, aux_sym_6921⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι h_step_30717 aux_sym_1632.2
      obtain ⟨i₀, t⟩ := aux_sym_357 h.1 aux_lem_31796 v₀
      have t : ∀ c ∈ aux_sym_9807 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (aux_sym_65 ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ aux_sym_9807 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.aux_sym_6944 w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.fld_1150.phi _ a ha).1) κ.aux_sym_3329 aux_sym_8152.1 h (aux_sym_9807 a) (fun _ => aux_sym_65 ha y)
            (fun c k i => a.aux_sym_6746.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := aux_injective_lem_273 _ (q.trans (t c m))
        refine ((aux_lem_4324 w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (aux_sym_65 ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.aux_sym_4775 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (aux_sym_6921 _ ⟨q, (h1.aux_sym_4775 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := aux_sym_2745 w e1 e2 aux_sym_7858 U
    obtain ⟨i, t⟩ := aux_sym_357 h.1 (aux_lem_7730 c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (aux_decl_349 (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (aux_sym_65 ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : aux_sym_10576 B U π := ⟨j, fun i => (congrArg π (aux_sym_6810 i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) aux_sym_1632.2 (u.map e.ι)
    obtain ⟨r, aux_sym_783, k⟩ := up aux_sym_1632.2 el eps w e1 aux_sym_7858 (fun c m => (X.aux_lem_28916 _ aux_sym_1632.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (aux_sym_6786 c).imp fun _ => (X.aux_sym_4537 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using of_ring_hom_lem_150 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, aux_sym_10396, u'⟩ := e.fld_1150.fld_1698 M aux_sym_3979 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (aux_lem_11361 aux_sym_1632.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp aux_sym_783) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.aux_sym_4775 _).trans (aux_decl_349 s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ aux_sym_1632.2
    obtain ⟨z', rfl⟩ := k ζ j' (aux_lem_11361 aux_sym_1632.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.aux_sym_4775 _).symm.trans j', aux_sym_10396, h2.map z'⟩
  · have ok := aux_sym_10933.aux_lem_7800 e ha l
    obtain ⟨I, rfl⟩ := (aux_sym_5134 _ _ _ ok _ rfl _ U w κ.aux_sym_3329).1 x nb.1 hu
    exact aux_sym_6274 _ _ _ ok _ rfl _ U w κ.aux_sym_3329 I k (aux_sym_9570 ha κ e1 inc l I))
end aux_sym_6671.aux_sym_6390.N
