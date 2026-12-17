module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace81
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationDefs2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure AuxNs6782 where
  frame : Φ → Frame F K
  fld_2796 : HeightOneSpectrum (𝓞 F) → Set Φ
  place_fld_2 : InfinitePlace F → Set Φ
  fld_2265 : ∀ l, (fld_2796 l).Nonempty
  fld_2516 : ∀ v, (place_fld_2 v).Nonempty

def Frame.auxDef_6991 (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.polyTraceDef (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace AuxNs6782

variable (S : AuxNs6782 F K Φ)

def aux_decl_65 (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.fld_2796 l, (S.frame c).triv k s ∈ (S.frame c).aux_decl_438 l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.aux_mem_lem_1726 (l.valuation_le_one a) (h.2 c hc)⟩

def aux_decl_422 (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.aux_decl_65 E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.place_fld_2 v, (S.frame c).aux_sym_109 v B ((S.frame c).triv k s)

structure SubmoduleStruct (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).aux_sym_327 ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).AuxNs314 D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem aux_lem_556 : s ∈ S.aux_decl_65 E k l ↔
    s ∈ E ∧ ∀ c ∈ S.fld_2796 l, (S.frame c).triv k s ∈ (S.frame c).aux_decl_438 l := Iff.rfl

theorem aux_iff_lem_59 : s ∈ S.aux_decl_422 E k ↔ ∀ l, s ∈ S.aux_decl_65 E k l := Submodule.mem_iInf _

private theorem aux_nonempty_lem_78 : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem aux_mem_lem_1398 (h : s ∈ S.aux_decl_422 E k) : s ∈ E := by
  obtain ⟨l⟩ := aux_nonempty_lem_78 (F := F)
  exact (aux_iff_lem_59.1 h l).1

theorem aux_mem_lem_1531 {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.aux_decl_65 E k l) : c • s ∈ S.aux_decl_65 E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.aux_mem_lem_1726 hc (h.2 c' hc')⟩

theorem aux_mem_lem_585 (h : s ∈ S.aux_decl_65 E k l) (h' : t ∈ S.aux_decl_65 E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.aux_decl_65 E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.aux_eq_lem_9717]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem prod_eq_lem_60 (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem prod_mem_lem_30 {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.aux_decl_422 E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.aux_decl_422 E' (k * m) := by
  refine aux_iff_lem_59.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [prod_eq_lem_60]
  exact Subring.prod_mem _ fun i _ => (aux_iff_lem_59.1 (h i) l).2 c hc

theorem iff_of_poly_lem_22 {c : Φ} (hc : S.fld_2796 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).AuxNs4021 l W y G) {n D : ℕ} (hE : S.SubmoduleStruct E k n D) :
    s ∈ S.aux_decl_65 E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [aux_lem_556, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.aux_mem_lem_2403, hW.aux_lem_19938 (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem norm_le_lem_48 {c : Φ} (hc : c ∈ S.place_fld_2 v) (s : K) :
    (S.frame c).aux_sym_109 v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.place_fld_2 v => (S.frame c).aux_sym_109 v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem norm_eq_lem_8 (s : K) :
    ∃ c ∈ S.place_fld_2 v, S.norm B k v s = (S.frame c).aux_sym_109 v B ((S.frame c).triv k s) := by
  have := (S.fld_2516 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.place_fld_2 v => (S.frame c).aux_sym_109 v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem norm_le_lem_4 (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.norm_eq_lem_8 (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.aux_le_lem_63 _

theorem norm_le_lem_8 (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.norm_eq_lem_8 (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.aux_le_lem_8509 _ _).trans (add_le_add (norm_le_lem_48 hc s) (norm_le_lem_48 hc t))

omit [NumberField F] [Finite Φ] in
theorem aux_eq_lem_118 (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.aux_eq_lem_4080]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem norm_le_lem_3 (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.norm_eq_lem_8 (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.aux_eq_lem_9717]
  exact (Frame.aux_le_lem_7651 _ _).trans
    (mul_le_mul (norm_le_lem_48 hc s) (norm_le_lem_48 hc t) (Frame.aux_le_lem_63 _) (norm_le_lem_4 s))

theorem norm_prod_le_lem {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.norm_eq_lem_8 (B := B) (k := 0) (v := v) 1
    have h1 := Frame.aux_eq_lem_7836 (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (norm_le_lem_3 _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_le_lem_4 _))

end AuxNs6782

end aux_sym_5167.aux_sym_3096
