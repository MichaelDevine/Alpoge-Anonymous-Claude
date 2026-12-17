import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96.DerivationAlgHomNs3

open AuxNs6291 Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

omit [AuxNs699 k K] in
theorem alg_hom_ne_zero_lem_29 (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def aux_sym_124 (X : Frame k K) (c : k) : Set (aux_sym_9762 k K) := {y | y.aux_decl_218 1 (X.x - algebraMap k K c)}

theorem aux_lem_16053 (hL : AuxNs2638) (X : Frame k K) (c : k) : (aux_sym_124 X c).Finite :=
  (hL.fld_2726 k K _ (alg_hom_ne_zero_lem_29 X c)).subset fun P hP => by
    have h1 := (P.aux_iff_lem_967 (alg_hom_ne_zero_lem_29 X c)).mp hP
    show P.aux_sym_61 (X.x - algebraMap k K c) ≠ 0
    omega

omit [AuxNs699 k K] in
theorem sum_eq_lem_911 (X : Frame k K) (c : k) (ψ : aux_sym_9762 k K → k) : aux_sym_5526 X c ψ = ∑ᶠ y ∈ aux_sym_124 X c, ψ y := rfl

theorem aux_iff_lem_1827 (hL : AuxNs2638) (X : Frame k K) (c : k) (P : aux_sym_9762 k K) :
    P ∈ aux_sym_124 X c ↔ P.aux_decl_218 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 h⟩
    have h1 := hL.aux_sym_3120 k K P 0 _ _ (P.aux_lem_27824 (by norm_num) h) (P.aux_sym_1816 hL.fld_124 c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, aux_sym_6589⟩
    have h1 := P.aux_sym_1310 hL.aux_sym_7926 h0
    rwa [aux_sym_6589] at h1

variable {s : ℕ}

def aux_sym_296 (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def aux_decl_164 (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (aux_sym_9762 k K) :=
  if aux_sym_296 b p ∈ Set.range b then ∅ else aux_sym_124 X (aux_sym_296 b p)

theorem i_union_eq_lem_13 (hL : AuxNs2638) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    aux_sym_7090 X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), aux_decl_164 X b p := by
  ext P
  simp only [aux_sym_7090, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, aux_sym_6589⟩
    have hp : aux_sym_296 b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [aux_sym_296, aux_sym_6589]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [aux_decl_164, hp ▸ hnr, ↓reduceIte]
    exact (aux_iff_lem_1827 hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [aux_decl_164] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, aux_sym_6589⟩ := (aux_iff_lem_1827 hL X _ P).mp hp
      exact ⟨h0, aux_sym_6589 ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [aux_sym_6589]; rfl⟩

theorem aux_lem_23006 (hL : AuxNs2638) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (aux_sym_7090 X b L).Finite := by
  rw [i_union_eq_lem_13 hL]
  refine Set.finite_iUnion fun p => ?_
  rw [aux_decl_164]
  split_ifs
  · exact Set.finite_empty
  · exact aux_lem_16053 hL X _

end One

section auxDef_4963

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [AuxNs699 k₀ F₀]
  [∀ i, AuxNs699 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)}

theorem eventually_eq_lem_45 (hL : AuxNs2638) (h_step_53029 : AuxNs6770 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (aux_sym_2720 : aux_sym_2941 U φ Φ sp) (c : k₀) : ∀ᶠ i in U, aux_sym_124 (X i) (φ i c) = sp i '' aux_sym_124 X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with h_step_21895
  have aux_sym_706 : f ≠ 0 := alg_hom_ne_zero_lem_29 X₀ c
  have aux_sym_5944 := hL.fld_2726 k₀ F₀ f aux_sym_706
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [h_step_53029.hom.aux_sym_60 X₀.x (algebraMap k₀ F₀ c), hx, h_step_53029.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : aux_sym_9762 k₀ F₀ | P.aux_sym_61 f ≠ 0}, ((sp i P).aux_decl_218 1 (Φ i f) ↔ P.aux_decl_218 1 f) :=
    (eventually_all_finite aux_sym_5944).mpr fun P _ => aux_sym_2720.ge P 1 f
  filter_upwards [hf, h1, aux_sym_2720.aux_sym_1139 f, h_step_53029.hom.aux_sym_356 aux_sym_706] with i hfi h_step_36359 h_step_1037 aux_sym_8036
  ext Q
  simp only [aux_sym_124, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← h_step_21895]
  constructor
  · intro hQ
    have h_step_8187 := (Q.aux_iff_lem_967 aux_sym_8036).mp hQ
    obtain ⟨P, hP, rfl⟩ := h_step_1037 Q (by omega)
    exact ⟨P, (h_step_36359 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.aux_iff_lem_967 aux_sym_706).mp hP
    exact (h_step_36359 P (show P.aux_sym_61 f ≠ 0 by omega)).mpr hP

omit [AuxNs699 k₀ F₀] [∀ i, AuxNs699 k (F i)] in
theorem eventually_lem_25 (aux_sym_2720 : aux_sym_2941 U φ Φ sp) {S : Set (aux_sym_9762 k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (aux_sym_2720.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra aux_sym_8036
  exact hi P hP P' hP' aux_sym_8036 he

theorem eventually_eq_lem_10 (hL : AuxNs2638) (h_step_53029 : AuxNs6770 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (aux_sym_2720 : aux_sym_2941 U φ Φ sp) (c : k₀) (h_step_36782 : aux_sym_9762 k₀ F₀ → k₀) (ψ : ∀ i, aux_sym_9762 k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_step_36782 P)) :
    ∀ᶠ i in U, aux_sym_5526 (X i) (φ i c) (ψ i) = φ i (aux_sym_5526 X₀ c h_step_36782) := by
  have hS := aux_lem_16053 hL X₀ c
  filter_upwards [eventually_eq_lem_45 hL h_step_53029 hx aux_sym_2720 c, eventually_lem_25 aux_sym_2720 hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, h_step_53029.const.aux_sym_39 hS.toFinset h_step_36782] with i h1 h2 h3 h4
  rw [sum_eq_lem_911, sum_eq_lem_911, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem eventually_eq_lem_11 (hL : AuxNs2638) (h_step_53029 : AuxNs6770 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (aux_sym_2720 : aux_sym_2941 U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, aux_sym_7527 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (aux_sym_7527 X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [aux_sym_2720.val P f, aux_sym_2720.val P (z 0), aux_sym_2720.val P (z 1),
      h_step_53029.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      h_step_53029.const.mul (P.val f) (P.val (z 0) ^ J.2.1), h_step_53029.const.pow (P.val (z 0)) J.2.1,
      h_step_53029.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 aux_sym_10106 h7
    rw [h4, h5, aux_sym_10106, h7, h1, h2, h3]
  filter_upwards [eventually_eq_lem_10 hL h_step_53029 hx aux_sym_2720 (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, h_step_53029.const.natCast J.1] with i h1 h2
  simp only [aux_sym_7527]
  rw [← h2]
  exact h1

theorem eventually_eq_lem_47 (hL : AuxNs2638) (h_step_53029 : AuxNs6770 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (aux_sym_2720 : aux_sym_2941 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, aux_decl_164 (X i) (fun j => φ i (b j)) p = sp i '' aux_decl_164 X₀ b p := by
  have ht : ∀ᶠ i in U, aux_sym_296 (fun j => φ i (b j)) p = φ i (aux_sym_296 b p) := by
    filter_upwards [h_step_53029.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      h_step_53029.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), h_step_53029.const.aux_sym_60 (b p.2.1) (b p.1),
      h_step_53029.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [aux_sym_296, aux_sym_296, h1, h2, h3, h4]
  by_cases hr : aux_sym_296 b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : aux_sym_296 (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : aux_sym_296 b p ∈ Set.range b := ⟨m, hm⟩
    simp only [aux_decl_164, h1, h2, ↓reduceIte, Set.image_empty]
  · have aux_sym_8036 : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (aux_sym_296 b p) :=
      eventually_all.mpr fun m => h_step_53029.const.aux_sym_82 fun h => hr ⟨m, h⟩
    filter_upwards [ht, aux_sym_8036, eventually_eq_lem_45 hL h_step_53029 hx aux_sym_2720 (aux_sym_296 b p)] with i h1 h2 h3
    have h4 : aux_sym_296 (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [aux_decl_164, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem eventually_eq_lem_51 (hL : AuxNs2638) (h_step_53029 : AuxNs6770 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (aux_sym_2720 : aux_sym_2941 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, aux_sym_7090 (X i) (fun j => φ i (b j)) L = sp i '' aux_sym_7090 X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => eventually_eq_lem_47 hL h_step_53029 hx aux_sym_2720 b (L := L) p] with i hi
  rw [i_union_eq_lem_13 hL, i_union_eq_lem_13 hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end auxDef_4963

end aux_sym_5167.AuxNs6225.AuxNs96.DerivationAlgHomNs3

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291 DerivationAlgHomNs3

theorem aux_lem_4941 : auxDef_2391 := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_53029 X₀ X sp hx aux_sym_2720
  exact ⟨fun c h_step_36782 ψ hψ => eventually_eq_lem_10 hL h_step_53029 hx aux_sym_2720 c h_step_36782 ψ hψ, fun z J f => eventually_eq_lem_11 hL h_step_53029 hx aux_sym_2720 z J f,
    fun s b L => ⟨aux_lem_23006 hL X₀ b L, eventually_eq_lem_51 hL h_step_53029 hx aux_sym_2720 b L⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs96
