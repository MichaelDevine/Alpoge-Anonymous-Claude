import Proofs.Matrix.MatrixSubmoduleLinearMap114

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module NumberField
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_injective_lem_79 aux_eq_lem_11509)
open W (aux_sym_8415 aux_sym_816 auxDef_194)
variable {F : Type} [Field F] [NumberField F] {D₀ D : AuxStruct54}
structure aux_sym_7730 (ι : aux_sym_3340 D₀ D) (ω : F →+* aux_sym_5046 D.n ℚ) (e : aux_sym_5046 D₀.n F) (P : aux_sym_9930 D₀.n D.n F) : Prop where
  aux_sym_10448 : auxDef_194 D
  aux_sym_10091 : ∃ X, aux_sym_8415 D₀ D ι 1 X
  aux_sym_5619 : Set.range ω = W.auxDef_2239 D
  aux_sym_5846 : ∀ a, aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : aux_sym_3583 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ aux_sym_7755 x}
  lt : AuxStruct24 D₀.L e P
  aux_sym_2211 : aux_sym_10518 D.L D₀.L P
  om : ∀ f, P * aux_sym_3042 F (ω f) = f • P
  io : P * aux_sym_3042 F ι = e
theorem aux_sym_1070 [IsTotallyReal F] (s : auxDef_194 D₀) {ε : aux_sym_5046 D₀.n F} (c : ε ∈ aux_decl_138 D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ aux_decl_138 D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, aux_sym_7730 (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := aux_sym_5846 c id
  obtain ⟨L', l⟩ := h.aux_decl_27
  obtain ⟨ω, hω⟩ := h.aux_sym_165
  obtain ⟨ι, hι⟩ := h.aux_sym_850 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ aux_sym_8060 D₀.L) => h.aux_sym_283 l hι p
  have gen : ∀ f x, P *ᵥ aux_sym_10744 F (ω f *ᵥ AuxNs2752.aux_sym_3395 ι *ᵥ x) = ε *ᵥ (f • aux_sym_10744 F x) := fun f x => by
    rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have aux_sym_7769 : ∀ x w, P *ᵥ aux_sym_10744 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ AuxNs2752.aux_sym_3395 ι *ᵥ Pi.single i 1 := fun x w q => h.aux_eq_lem_2303 (by
    rw [show aux_sym_10744 F (∑ i, ω (w i) *ᵥ AuxNs2752.aux_sym_3395 ι *ᵥ Pi.single i 1) = ∑ i, aux_sym_10744 F (ω (w i) *ᵥ AuxNs2752.aux_sym_3395 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [aux_sym_10744, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, aux_eq_lem_8214])
  have dq := fun x => aux_sym_7769 x (P *ᵥ aux_sym_10744 F x) (by rw [mulVec_mulVec, h.aux_sym_35])
  have aux_sym_7403 : ∀ x, P * aux_sym_3042 F (ad L' ℚ (AuxNs2752.aux_sym_3395 ι *ᵥ x)) = aux_sym_3042 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← aux_eq_lem_13835, l, ← aux_sym_2247, mulVec_mulVec, hι, h.aux_eq_lem_6572, aux_eq_lem_13835]
  have aux_sym_2211 : ∀ x, AuxNs2752.aux_sym_3395 ι * ad D₀.L ℚ x = ad L' ℚ (AuxNs2752.aux_sym_3395 ι *ᵥ x) * AuxNs2752.aux_sym_3395 ι := fun x => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc _ P, hι, ← aux_eq_lem_13835, aux_sym_3892.1 c])
  have ker := (s.2 (LinearMap.ker (AuxNs2752.aux_sym_3395 ι).mulVecLin) fun x y (e : AuxNs2752.aux_sym_3395 ι *ᵥ y = 0) => show AuxNs2752.aux_sym_3395 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, aux_sym_2211, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show AuxNs2752.aux_sym_3395 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_eq_zero_lem_18, Matrix.mul_zero])
  have aux_sym_1860 : ∀ f, ω f ∈ aux_decl_138 L' ℚ := fun f => aux_sym_3892.2 fun z => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← aux_eq_lem_13835, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have aux_sym_5619 : ∀ ψ ∈ aux_decl_138 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * aux_sym_3042 F (ψ * AuxNs2752.aux_sym_3395 ι) ∈ aux_decl_138 D₀.L F := aux_mem_lem_221 fun x => by
      rw [Matrix.mul_assoc, ← eq_of_matrix_lem_643, Matrix.mul_assoc, aux_sym_2211, ← Matrix.mul_assoc ψ, aux_sym_3892.1 a, Matrix.mul_assoc, eq_of_matrix_lem_643,
        ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [aux_eq_lem_2951 D₀.mem b c, ← Matrix.mul_assoc, h.aux_sym_35, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← eq_of_matrix_lem_643] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, aux_eq_lem_2951 (pt _ D₀.mem) (aux_sym_1860 t) (aux_sym_1860 _), aux_eq_lem_2951 (pt _ D₀.mem) a (aux_sym_1860 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.of_matrix_lem_155 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, AuxNs2752.aux_sym_3395 ι, ω, P, aux_lem_27038 (fun z => s.1 ?_) fun a u z => ?_, ⟨(aux_sym_9261 L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, aux_sym_2211, fun y a => aux_mem_lem_231 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => aux_sym_5619 ψ (aux_sym_3892.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ aux_sym_4713 ((⊥ : aux_sym_5898 m).comap (AuxNs2752.aux_sym_3395 ι).mulVecLin) := comap_iff_of_matrix_lem.2 ((show aux_sym_4062 (AuxNs2752.aux_sym_3395 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (aux_lem_31391 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := aux_sym_5619 a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, aux_sym_3892.1 (aux_sym_1860 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact aux_sym_3892.1 (aux_sym_1860 f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [aux_sym_7769 (aux_sym_7755 x) (aux_sym_10762 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [aux_eq_lem_2050, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (aux_sym_10762 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [aux_eq_lem_6205]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : aux_sym_3340 D₀ D} {ω : F →+* aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D₀.n F} {P : aux_sym_9930 D₀.n D.n F} (i : F →+* auxDef_8242 l)
variable (P) in
def aux_sym_8905 : aux_sym_3583 D.n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_3583 D₀.n (auxDef_8242 l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (auxDef_8242 l)).compLeft _
omit [NumberField F] in
theorem aux_eq_lem_4177 (b : aux_sym_3583 D.n ℚ_[l]) : aux_sym_8905 P i b = P.map i *ᵥ (aux_sym_1197 l ∘ b) := rfl
variable (P) in
structure aux_sym_6738 (ε : aux_sym_5046 D.n ℚ_[l]) : Prop where
  c : ε ∈ aux_decl_138 D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, aux_sym_8905 P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : aux_sym_5046 D.n ℚ_[l]} {a b : aux_sym_3583 D.n ℚ_[l]} {V : aux_sym_6650 D.n ℚ_[l]}
omit [NumberField F] in
theorem aux_sym_6738.aux_sym_35 (t : aux_sym_6738 P i ε) (b : aux_sym_3583 D.n ℚ_[l]) : aux_sym_8905 P i (ε *ᵥ b) = aux_sym_8905 P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem aux_sym_6738.inj (t : aux_sym_6738 P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : aux_sym_8905 P i a = aux_sym_8905 P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace aux_sym_7730
variable (h : aux_sym_7730 ι ω e P)
include h
omit [Fact l.Prime] in
theorem aux_sym_1860 (f : F) : ω f ∈ aux_decl_138 D.L ℚ := aux_sym_3892.2 (h.aux_sym_5619.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = aux_sym_7836.aux_sym_3395 A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.aux_sym_850 (b • P₀)
  refine ⟨B, h.lt.of_matrix_lem_155 ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (aux_sym_10762 F) _ _).symm)
omit [Fact l.Prime] in
theorem aux_sym_4680 (a : aux_sym_3583 D.n ℤ) : aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ ι *ᵥ aux_sym_7755 x} := by
  refine Submodule.span_mono ?_ (h.aux_sym_5846 a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => aux_injective_lem_79 ?_⟩, by rw [r]⟩
  simp only [aux_eq_lem_11509]
  rw [show aux_sym_2902.aux_sym_3395 (ad D.L ℤ a) = _ from aux_eq_lem_10227 (Int.castRingHom ℚ) a]
  exact aux_eq_lem_14165 (r ▸ h.aux_sym_1860 b : aux_sym_7836.aux_sym_3395 A ∈ _) _ _
theorem aux_sym_1028 (a b) : aux_sym_8905 P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (aux_sym_8905 P i a) *ᵥ aux_sym_8905 P i b := by
  rw [aux_eq_lem_4177, aux_eq_lem_2050, aux_eq_lem_10227, (of_matrix_ring_hom_lem i h.aux_sym_2211).aux_sym_1028, aux_eq_lem_4177, aux_eq_lem_4177]
theorem pm {r : ℕ} (A : aux_sym_9930 D.n r ℚ) (b) : aux_sym_8905 P i (aux_sym_3042 ℚ_[l] A *ᵥ b) = (P * aux_sym_3042 F A).map i *ᵥ (aux_sym_1197 l ∘ b) := by
  rw [aux_eq_lem_4177, aux_eq_lem_2050, eq_of_matrix_ring_hom_lem_15, mulVec_mulVec, Matrix.map_mul, eq_of_matrix_ring_hom_lem_15]
theorem aux_sym_6979 (f : F) (b) : aux_sym_8905 P i (aux_sym_3042 ℚ_[l] (ω f) *ᵥ b) = i f • aux_sym_8905 P i b := by
  rw [h.pm, h.om, aux_eq_lem_4177, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem aux_decl_151 (b) : aux_sym_8905 P i (aux_sym_3042 ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (aux_sym_1197 l ∘ b) := by rw [h.pm, h.io]
theorem aux_sym_9551 (b) : e.map i *ᵥ aux_sym_8905 P i b = aux_sym_8905 P i b := by rw [aux_eq_lem_4177, mulVec_mulVec, ← Matrix.map_mul, h.lt.aux_sym_35]
theorem aux_sym_4538 : e.map i ∈ aux_decl_138 D₀.L (auxDef_8242 l) ∧ e.map i * e.map i = e.map i := ⟨aux_sym_10330 i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : aux_sym_6650 D₀.n (auxDef_8242 l)} (u : ∀ b, aux_sym_8905 P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  aux_sym_9875 (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← eq_of_ring_hom_lem_31 (aux_sym_1197 l), ← h.aux_decl_151]; exact u _) x
variable (i) in
theorem aux_lem_30891 : ∃ ε, aux_sym_6738 P i ε := by
  obtain ⟨ε, c, d, r⟩ := aux_sym_3763 D.mem (N := LinearMap.ker (aux_sym_8905 P i)) (aux_lem_1043.2 fun x b u => by
    rw [LinearMap.mem_ker, h.aux_sym_1028, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, linear_map_iff_lem_3 d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem aux_sym_472 (s : ∀ f, ∀ v ∈ V, aux_sym_3042 ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (aux_sym_8905 P i), c • w ∈ V.map (aux_sym_8905 P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.aux_sym_6979, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem aux_sym_110 (t : aux_sym_6738 P i ε) (s : ∀ f, ∀ v ∈ V, aux_sym_3042 ℚ_[l] (ω f) *ᵥ v ∈ V) (m : aux_sym_8905 P i b ∈ Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (auxDef_8242 l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (auxDef_8242 l)).injective)
  have en : ∀ b (t : auxDef_8242 l), (fun k => (φ ((t • aux_sym_8905 P i b) k)).1) = (φ t).1 • aux_sym_8905 P i b := fun b t => funext fun k => by
    have : aux_sym_8905 P i b k ∈ A := show ∑ j, i (P k j) * aux_sym_1197 l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (alg_hom_eq_of_linear_map_lem_3 φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (V : Set _)), ∀ t : auxDef_8242 l, (fun k => (φ ((t • w) k)).1) ∈ V.map (aux_sym_8905 P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.aux_sym_472 s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ aux_mem_lem_651 (fun X c => (h.aux_sym_5619.ge (aux_sym_3892.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : aux_sym_6738 P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ aux_sym_8905 P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : aux_sym_6650 D.n ℚ_[l]).map (aux_sym_8905 P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← aux_eq_lem_8214, ← eq_of_ring_hom_lem_31 (aux_sym_1197 l), ← h.aux_decl_151]
    exact h.aux_sym_472 (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.aux_sym_35 b).trans q⟩
theorem aux_sym_10648 (u : a ∈ aux_sym_9307 D.L V) : aux_sym_8905 P i a ∈ aux_sym_9307 D₀.L (Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (V : Set _))) :=
  aux_iff_lem_1782.2 ((Submodule.span_le (p := (Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (V : Set _))).comap (ad D₀.L _ (aux_sym_8905 P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, aux_iff_lem_1782.1 u v w, q ▸ h.aux_sym_1028 a v⟩)
theorem aux_sym_68 (aux_sym_5684 : numberFieldSubmoduleRingHomDef_2) (t : aux_sym_6738 P i ε) (d : AuxNs3201 D₀.L (LinearMap.range (e.map i).mulVecLin)) : aux_sym_360 D ε := by
  refine ⟨⟨t.id, aux_sym_3892.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    aux_lem_1043.2 fun x _ ⟨b, q⟩ => ⟨_, (aux_eq_lem_14165 t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    aux_sym_5684 F _ ω l ε h.int (mem_of_submodule_lem_60 (fun X c => Submodule.subset_span ⟨X, h.aux_sym_5619.ge (aux_sym_3892.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := aux_sym_3763 D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.aux_sym_110 t (fun f w m => ?_) ((aux_eq_lem_12931 (V := Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (V : Set _))) h.aux_sym_4538.1 h.aux_sym_4538.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((linear_map_iff_lem_3 t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.aux_sym_9551 x⟩)
    (h.top fun b => h.aux_sym_10648 (n.ge trivial))).ge ⟨_, h.aux_sym_9551 b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨aux_sym_3042 _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_2951 D.mem c (aux_mem_lem_1184 (h.aux_sym_1860 f))]⟩
open Polynomial in
theorem aux_sym_8686 (t : aux_sym_6738 P i ε) {i' : F →+* auxDef_8242 l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : aux_sym_8905 P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* auxDef_8242 l) (Q : ℚ_[l][X]) b, aux_sym_8905 P j (aeval (aux_sym_3042 ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • aux_sym_8905 P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.aux_sym_6979, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, aux_eq_lem_2951 D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (aux_mem_lem_1184 (h.aux_sym_1860 a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, AuxNs4533.norm_eq_lem_73]
end aux_sym_7730
end aux_sym_6671.E7
