import Proofs.Matrix.MatrixSubmoduleLinearMapEq65
import Proofs.Padic.PadicMatrixSubmoduleEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504 Complex Filter Topology
open aux_sym_7836 (AuxNs4060)
variable {D : AuxStruct54} {l : ℕ} {𝔱 : aux_sym_5898 D.n} {H : AuxNs4060 D.n l} {P : aux_sym_5046 D.n ℂ} {σ τ : aux_sym_5908} {i j k o o' : Fin D.n} {x : aux_sym_3583 D.n ℂ}

variable (P σ i j) in
abbrev aux_sym_3505 : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def aux_sym_9324 : Prop := ∀ σ : aux_sym_5908, S σ (P *ᵥ x) = P *ᵥ x
theorem aux_eq_lem_8307 : S σ (aux_sym_8738 j) = aux_sym_8738 j := funext fun i => show σ (aux_sym_8738 j i) = _ by by_cases e : i = j <;> simp [e]
theorem aux_eq_lem_13266 (s : Std H) {ν h h'} (a : AuxNs165 H ν h) (b : AuxNs165 H ν h') : h = h' :=
  sub_eq_zero.1 (aux_eq_zero_lem_1426 s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem aux_eq_lem_15047 (c : x ∈ aux_sym_8497 H) : aux_decl_274 H i (S σ x) = σ (aux_decl_274 H i x) := smul_left_injective ℂ (aux_ne_zero_lem_291 (i := i)) (by
  simp only [← aux_eq_lem_7534 (aux_mem_lem_2645 σ c)]
  rw [← aux_eq_lem_8307 (σ := σ), ← aux_eq_lem_8101, aux_eq_lem_7534 c, eq_of_complex_lem_864])
theorem aux_eq_lem_9745 (s : Std H) {ν h} (a : AuxNs165 H ν h) : S σ h = h := aux_eq_lem_13266 s ⟨aux_mem_lem_2645 σ a.1, fun i => by rw [aux_eq_lem_15047 a.1, a.2, map_intCast]⟩ a
namespace aux_sym_6412
variable (d : aux_sym_6412 D 𝔱 H P)
include d
theorem aux_sym_8248 (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.aux_sym_9299, eq_of_matrix_complex_lem_243]
theorem aux_sym_5479 : P *ᵥ aux_sym_8738 j ≠ 0 := fun z => aux_ne_zero_lem_291 (by rw [← d.aux_sym_326 (aux_sym_8738 _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem aux_lem_18319 {c : ℂ} (e : S σ (P *ᵥ aux_sym_8738 j) = c • P *ᵥ aux_sym_8738 i) : aux_sym_3505 P σ i j := fun z => aux_ne_zero_lem_852 (σ := σ) d.aux_sym_5479 (by
  have := congrFun (d.inj ((d.aux_sym_8248 σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [aux_eq_lem_8307, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem aux_eq_lem_13480 (r : aux_sym_3505 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ aux_sym_8738 j) = (P⁻¹ * P.map σ) i j • P *ᵥ aux_sym_8738 i := by
  rw [d.aux_sym_8248, aux_eq_lem_8307, (d.sj σ).aux_sym_139 r ((d.sj σ).aux_ne_zero_lem_383 r f), mulVec_smul]
theorem aux_exists_lem_231 (σ j) : ∃ i, aux_sym_3505 P σ i j := by
  by_contra! f
  exact aux_ne_zero_lem_852 (σ := σ) (d.aux_sym_5479 (j := j)) (by rw [d.aux_sym_8248, aux_eq_lem_8307, show _ *ᵥ aux_sym_8738 j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem aux_eq_lem_5961 (r : aux_sym_3505 P σ i j) (r' : aux_sym_3505 P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).aux_eq_lem_5298 r r' rfl) ((d.sj σ).aux_ne_zero_lem_383 r f)
theorem aux_lem_29957 (r : aux_sym_3505 P σ i j) (r' : aux_sym_3505 P τ j k) (f : H.wt k ≠ 0) : aux_sym_3505 P (τ.trans σ) i k := d.aux_lem_18319 (by
  rw [← aux_eq_lem_10052, d.aux_eq_lem_13480 r' f, eq_of_complex_lem_864, d.aux_eq_lem_13480 r ((d.sj τ).aux_ne_zero_lem_383 r' f), smul_smul])
theorem aux_lem_12147 (r : aux_sym_3505 P σ i j) (f : H.wt j ≠ 0) : aux_sym_3505 P σ.symm j i := d.aux_lem_18319 (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← aux_eq_lem_4070 σ (P *ᵥ aux_sym_8738 j), d.aux_eq_lem_13480 r f, eq_of_complex_lem_864, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem aux_lem_3729 (e : P.map σ = P) : aux_sym_3505 P σ j j := by simp [aux_sym_3505, e, d.aux_sym_4565]
theorem aux_lem_963 (a : aux_sym_3583 D.n ℚ) : aux_sym_9324 P (P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a)) := fun σ => by rw [d.aux_sym_9299, ← LT.aux_eq_lem_16066]; exact LT.aux_eq_lem_2510 σ a
theorem aux_eq_lem_4203 (a : aux_sym_9324 P x) (c : x ∈ aux_sym_8497 H) (r : aux_sym_3505 P σ i j) : σ (aux_decl_274 H j x) = aux_decl_274 H i x := by
  rw [← aux_eq_lem_15047 c, (d.sj σ).aux_sym_6188 (aux_mem_lem_2645 σ c) r, d.inj ((d.aux_sym_8248 σ x).symm.trans (a σ))]
theorem aux_eq_lem_15657 (a : aux_sym_9324 P x) (r : aux_sym_3505 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • aux_sym_8738 j)) = P *ᵥ (x i • aux_sym_8738 i) := by
  obtain ⟨V, w⟩ := (d.sj σ).aux_sym_5312
  rw [mulVec_smul, eq_of_complex_lem_864, d.aux_eq_lem_13480 r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.aux_sym_8248 σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem aux_eq_lem_941 {y} (m : y ∈ aux_sym_4713 𝔱) : star (aux_decl_274 H j (P⁻¹ *ᵥ aux_sym_135 y)) = -aux_decl_274 H j (P⁻¹ *ᵥ aux_sym_135 y) :=
  (LT.aux_sym_3752 D.mem (aux_injective_lem_170 ((aux_eq_lem_7569 _ _).trans ((M.aux_eq_zero_lem_615 d.aux_sym_7269 _ (M.aux_sym_3800 d.aux_sym_7269.1.2.2) _ (M.aux_sym_3800 m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.aux_sym_5479 (by
      conv_lhs => rw [← d.aux_sym_9299 (aux_sym_135 y)]
      rw [← complex_eq_lem_416, ← d.aux_decl_389, aux_eq_lem_7534 (d.aux_sym_741 (M.aux_sym_3800 m)), mulVec_smul])
theorem aux_lem_14878 (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : aux_sym_3505 P aux_sym_4629 k j := by
  obtain ⟨i, r⟩ := d.aux_exists_lem_231 aux_sym_4629 j
  obtain ⟨y, m, -, u⟩ := aux_decl_305 d.σ
  have := M.aux_lem_4604 (W := LinearMap.eqLocus (aux_decl_274 H k ∘ₗ P⁻¹.mulVecLin) (aux_decl_274 H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.aux_sym_741 (M.aux_sym_3800 (aux_sym_7515 b))
    rw [LT.aux_eq_lem_16066]
    exact (aux_lem_24452 d.σ c e).trans ((d.aux_eq_lem_941 (aux_sym_7515 b)).symm.trans (d.aux_eq_lem_4203 (d.aux_lem_963 t) c r))) ((d.aux_sym_1814 y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.aux_sym_326] using this)) (aux_sym_10.aux_ne_zero_lem_1050 e f)]
theorem aux_ne_zero_lem_719 : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := aux_decl_305 d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((aux_decl_274 H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.aux_sym_5937 _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.aux_lem_4604 (W := LinearMap.ker (aux_decl_274 H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.aux_sym_1814 y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.aux_sym_326] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show aux_decl_274 H o (P⁻¹ *ᵥ LT.aux_sym_5937 _ a.1) = 0 by rwa [LT.aux_eq_lem_16066]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem aux_sym_1032 (aux_sym_10991 : ∀ o, H.wt o ≠ 0 → ∃ W, AuxNs3201 D.L W ∧ P *ᵥ aux_sym_8738 o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ aux_sym_8738 o) = c • P *ᵥ aux_sym_8738 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ aux_sym_8738 o)) z = 0) (r : AuxNs6463 H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, AuxNs6463 H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, aux_sym_3505 P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, aux_sym_10.aux_sym_7723 H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (aux_sym_10.aux_sym_6287 d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (aux_sym_10.aux_sym_6287 d.σ).aux_sym_191, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, aux_sym_10.aux_sym_6287 d.σ, a⟩
  have cl : ∀ a b, (∃ σ, aux_sym_3505 P σ a k) → b = a ∨ b = op a → ∃ σ, aux_sym_3505 P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).aux_ne_zero_lem_383 u f
    ⟨_, d.aux_lem_29957 (d.aux_lem_14878 g (e ▸ (r.aux_sym_3150 a g).aux_sym_2786)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.aux_sym_3150 a g).aux_sym_191
  refine ⟨Finset.univ.filter fun o => (∃ σ, aux_sym_3505 P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.aux_sym_3150, r.co, fun o u => aux_sym_10.aux_sym_3209 (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v aux_sym_10896 eb' => ?_⟩, by simpa [r2] using ⟨_, d.aux_lem_3729 (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, aux_sym_692⟩ := cl o a u aux_sym_10896
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).aux_ne_zero_lem_383 ub f
    have t := d.aux_lem_29957 aux_sym_692 (d.aux_lem_12147 ub f) g
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_10991 b g
    rcases aux_sym_9490 (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.aux_eq_lem_5961 t (d.aux_lem_18319 w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (aux_sym_10.aux_sym_3209 p.ne'))).elim
      · rcases pm _ _ (aux_sym_10.aux_sym_3209 p.ne') aux_sym_10896 with e1 | e1 <;> rcases pm _ _ (aux_sym_10.aux_sym_3209 p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (aux_sym_144 (P *ᵥ aux_sym_8738 b) (P *ᵥ v) ▸ neg_mem (aux_sym_3055 _ _ aux_sym_2416))
      rw [d.aux_eq_lem_13480 t g, map_smul, LinearMap.smul_apply, ← d.aux_decl_389, ← d.aux_decl_389] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).aux_ne_zero_lem_383 u f
    have c := r.aux_sym_3150 a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.aux_sym_191, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.aux_sym_3150 _ c.aux_lem_193).aux_sym_191, c.aux_sym_191, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : AuxNs6463 H s op m ν h)
include r
theorem aux_sym_9405 {x₀ y : aux_sym_3583 D.n ℂ} (a₀ : aux_sym_9324 P x₀) (c : x₀ ∈ aux_sym_8497 H) (a : aux_sym_9324 P y) (u : o ∈ s) (u' : o' ∈ s) (e : aux_sym_3505 P σ o' o ∨ aux_sym_3505 P σ (op o') o) :
    S σ (P *ᵥ (aux_decl_274 H o x₀ • h o)) = P *ᵥ (aux_decl_274 H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o))) = P *ᵥ (y o' • aux_sym_8738 o' + y (op o') • aux_sym_8738 (op o')) ∧
    σ (aux_decl_274 H o x₀) ^ 2 = aux_decl_274 H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.aux_sym_3150 o (r.aux_sym_638 o u)
  have k : ∀ {a b μ ν' h'}, AuxNs1361 H a b μ ν' → AuxNs165 H ν' h' → aux_sym_3505 P σ a o → S σ (P *ᵥ (aux_decl_274 H o x₀ • h o)) = P *ᵥ (aux_decl_274 H a x₀ • h') ∧
      S σ (P *ᵥ (y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o))) = P *ᵥ (y a • aux_sym_8738 a + y b • aux_sym_8738 b) ∧
      σ (aux_decl_274 H o x₀) ^ 2 = aux_decl_274 H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have aux_sym_5336 : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.aux_sym_8248, aux_eq_lem_9745 d.σ (r.co o), (d.sj σ).aux_decl_387 e c1 c0 co (r.co o)]
    have aux_sym_5555 := d.aux_eq_lem_15657 a e c0.aux_sym_231
    have aux_sym_3657 := d.aux_eq_lem_15657 a ((d.sj σ).aux_sym_2786 e c1.aux_sym_231 c1.aux_sym_2786 c0.aux_sym_2786) c0.aux_lem_193
    have aux_sym_9236 := aux_eq_lem_8101 (L := D.L) σ (P *ᵥ (y o • aux_sym_8738 o)) (P *ᵥ (y (op o) • aux_sym_8738 (op o)))
    simp only [aux_sym_5555, aux_sym_3657, ← d.aux_decl_389 _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.aux_sym_2110 u, complex_eq_lem_430 d.σ c1 co, smul_smul] at aux_sym_9236
    rw [mulVec_smul, eq_of_complex_lem_864, aux_sym_5336, ← mulVec_smul] at aux_sym_9236
    have aux_sym_4183 := congrArg (aux_decl_274 H a') (d.inj aux_sym_9236)
    rw [map_smul, map_smul, co.2, c1.two] at aux_sym_4183
    refine ⟨by rw [mulVec_smul, eq_of_complex_lem_864, aux_sym_5336, d.aux_eq_lem_4203 a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, aux_sym_5555, aux_sym_3657, mulVec_add],
      by rw [d.aux_eq_lem_4203 a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) aux_sym_4183 using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.aux_sym_3150 o' (r.aux_sym_638 o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [aux_lem_24452 d.σ c c1.aux_sym_2786, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem aux_sym_3679 {a₀} {y : aux_sym_3583 D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀)) ≠ 0) (a : aux_sym_9324 P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      aux_sym_135 y₁ = P *ᵥ (P⁻¹ *ᵥ aux_sym_135 D.y₀ + ∑ o ∈ s, (aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 D.y₀) / 2) •
        ((z o)⁻¹ • (aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀)) • h o + (ε * y o) • aux_sym_8738 o + (ε * y (op o)) • aux_sym_8738 (op o)) - h o)) := by
  have c := d.aux_sym_741 (M.aux_sym_3800 (aux_sym_7515 m₀))
  have i0 := fun o => d.aux_eq_lem_941 (j := o) (aux_sym_7515 m₀)
  have h_step_29319 := d.aux_lem_963 a₀
  generalize P⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀) = x₀ at *
  have t := fun o u => d.aux_sym_9405 r h_step_29319 c a u u (.inr (d.aux_lem_14878 (r.aux_sym_638 o u) (r.aux_sym_3150 o (r.aux_sym_638 o u)).aux_sym_2786))
  choose! K hK using fun o u => aux_lem_29 (t o u).1
  choose! R hR using fun o u => aux_lem_29 (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / aux_decl_274 H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 D.y₀) / aux_decl_274 H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.aux_eq_lem_941 d.aux_sym_7269.1.2.2, neg_div_neg_eq])
  let f : ℝ → aux_sym_3583 D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have aux_sym_1305 : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (aux_decl_274 H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = aux_decl_274 H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      aux_sym_135 (f ε) = P *ᵥ (P⁻¹ *ᵥ aux_sym_135 D.y₀ + ∑ o ∈ s, (aux_decl_274 H o (P⁻¹ *ᵥ aux_sym_135 D.y₀) / 2) •
        ((aux_decl_274 H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (aux_decl_274 H o x₀ • h o + (ε * y o) • aux_sym_8738 o + (ε * y (op o)) • aux_sym_8738 (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.aux_sym_9299, mulVec_sum, show aux_sym_135 (f ε) = aux_sym_135 D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (aux_sym_135 (K o) + (ε : ℂ) • aux_sym_135 (R o)) - aux_sym_135 (K o)) from funext fun i => by simp [f, aux_sym_135]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (aux_sym_1305 ▸ E.AuxNs4262.eventually_nhds_lem_7 D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, aux_sym_1305⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.aux_sym_7321 (A := ⊤) (Ψ := Set.univ) (aux_decl_274 H · x₀) (ε * y ·) (fun o => aux_decl_274 H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have aux_sym_1524 := (aux_sym_5889 d.σ).1.aux_lem_22736 (aux_le_lem_6528 (Λ := ⊤) g1)
  have lm := (d.aux_decl_389.mul (aux_iff_lem_1783.2 aux_sym_1524.2)).mul (d.aux_decl_389.aux_decl_130 d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (complex_eq_lem_106 _).symm, (k ε p).2,
    ← g2 _ (d.aux_sym_741 (M.aux_sym_3800 d.aux_sym_7269.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul aux_sym_1524.1).mul (IsUnit.of_mul_eq_one _ d.aux_sym_4565)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← complex_eq_lem_416, ← lm _ _, M.aux_sym_10146, mulVec_neg]
end aux_sym_6412
theorem aux_sym_138 {s op m ν h} (r : AuxNs6463 H s op m ν h) {P' : aux_sym_5046 D.n ℂ} (a : aux_sym_8736 H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 aux_sym_2616 using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := aux_iff_lem_1783.1 ((a.aux_decl_130 e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← aux_eq_lem_9745 (σ := σ) r.σ (r.co o), ← eq_of_matrix_complex_lem_243, f2 o u, aux_eq_lem_9745 r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, aux_sym_8511, complex_eq_lem_502 (r.co _).1, complex_eq_lem_502 (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using of_complex_lem_714.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := aux_sym_10.aux_ne_zero_lem_562 (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.aux_decl_262 u u' ne, ← z] at t2
    rw [(r.aux_sym_3150 o (r.aux_sym_638 o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, of_complex_lem_714.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, aux_sym_2616 o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end aux_sym_6671.aux_sym_6390.aux_sym_8820
