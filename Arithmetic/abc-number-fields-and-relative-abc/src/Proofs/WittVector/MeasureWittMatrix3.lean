import Proofs.Matrix.MatrixSubmoduleZmodEq3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7019 aux_sym_2902 aux_sym_253)

theorem aux_sym_1164 : zmodPrimeDef_20 := by
  intro p _ _ m A _ _ Z aux_sym_5944
  have names : aux_sym_1256.AuxNs2909 fun ω k =>
      aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m) ω :=
    aux_sym_1256.AuxNs1767.aux_lem_1526 (Function.Embedding.refl ℕ) (1 : aux_sym_2902 p m) (aux_sym_6703 A)
  obtain ⟨g, hg⟩ := aux_sym_1256.conj' names.1 aux_sym_5944.1
      (aux_sym_1256.aux_sym_1069.aux_lem_22646 names aux_sym_5944)
  have ex : ∃ g : aux_sym_4202, ∀ k, aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ)
      (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold aux_decl_333
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249.aux_sym_1256 (AuxNs4788 AuxNs2909 aux_sym_1797 aux_sym_2902 aux_sym_253 aux_sym_7019)

namespace AuxNs889

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def aux_decl_629 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem sum_eq_lem_728 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    aux_decl_629 a f x = x + ∑ k, f k x • a k := by
  simp [aux_decl_629]

theorem aux_eq_lem_13970 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : aux_decl_629 a f (aux_decl_629 b f x) = aux_decl_629 (a + b) f x := by
  simp only [sum_eq_lem_728, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem aux_eq_lem_16214 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : aux_decl_629 0 f x = x := by
  simp [sum_eq_lem_728]

def aux_sym_4519 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (aux_decl_629 a f) (aux_decl_629 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, aux_eq_lem_13970 (fun j k => by simp [h]), add_neg_cancel,
          aux_eq_lem_16214]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, aux_eq_lem_13970 h, neg_add_cancel, aux_eq_lem_16214]; rfl)

def eventuallyFilterFinsuppDef (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : AuxNs4788 R :=
  ⟨aux_sym_4519 a f h, hf.mono fun n hn => by simp [aux_sym_4519, sum_eq_lem_728, hn]⟩

theorem sum_eq_of_eventually_filter_lem (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (eventuallyFilterFinsuppDef a f h hf).1 x = x + ∑ k, f k x • a k :=
  sum_eq_lem_728 a f x

theorem eq_of_eventually_filter_lem_6 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (eventuallyFilterFinsuppDef a f h hf).1 x 0 = x 0 := by
  rw [sum_eq_of_eventually_filter_lem]
  simp [ha]

theorem aux_lem_31689 [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (aux_sym_10642 : ∀ k, v k 0 = 0)
    (h_step_43690 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_step_20513 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : AuxNs4788 R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_step_20513]
  let E₁ := eventuallyFilterFinsuppDef v f h1 hf1
  let E₂ := eventuallyFilterFinsuppDef (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, eq_of_eventually_filter_lem_6 _ _ _ _ (fun k => by simp [hc0 k]),
      eq_of_eventually_filter_lem_6 _ _ _ _ aux_sym_10642]
  · rw [hmul, sum_eq_of_eventually_filter_lem, sum_eq_of_eventually_filter_lem]
    simp [f, h_step_43690, hc0]
  · rw [hmul, sum_eq_of_eventually_filter_lem, sum_eq_of_eventually_filter_lem]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_step_20513, hd]

theorem aux_eq_lem_8836 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => aux_sym_8036 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [aux_sym_4249.aux_sym_1256.aux_sym_297, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem card_le_lem_125 (A : Type) [Fintype A] (k : A) : 0 < aux_sym_6703 A k ∧ aux_sym_6703 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem aux_iff_lem_2005 {p m : ℕ} (x : aux_sym_7019 p m) : x ∈ aux_sym_4249.AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 ↔ x 0 = 0 := by
  have : aux_sym_4249.AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl h_step_17229 => hl (h_step_17229 ▸ h0)⟩

end AuxNs889

theorem aux_lem_16926 : AuxNs889 := by
  intro p _ m A A' _ _ _ _ Z L _ h_step_10613
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := AuxNs889.aux_eq_lem_8836 h_step_10613 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => aux_sym_6703 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (aux_sym_6703 A).injective (by simpa [c] using h)
  have hA := AuxNs889.card_le_lem_125 A
  have hA' := AuxNs889.card_le_lem_125 A'
  have h_step_54585 : ∀ j k, aux_sym_6703 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_step_10045 : ∀ β k, aux_sym_6703 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_step_35753, hS⟩ := AuxNs889.aux_lem_31689 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (aux_sym_6703 A k) 1) (fun j => Finsupp.lapply (aux_sym_6703 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_step_54585 j k])
        (fun j k => by simp [Ne.symm (h_step_54585 j k)])
    (fun j k => by simp [Finsupp.single_apply, (aux_sym_6703 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (aux_sym_6703 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (aux_sym_6703 A' β)
  have aux_sym_6589 : ∀ k l, (∀ β, aux_sym_6703 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (aux_sym_6703 A' β) := fun j x => by simp [ψ]
  have h_step_48820 : ∀ k β, v k (aux_sym_6703 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (aux_sym_6703 A').injective.eq_iff]
  have h_step_17786 : ∀ β, aux_sym_6703 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, aux_sym_4786, h_step_39840, hT⟩ := AuxNs889.aux_lem_31689 v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => aux_sym_6589 k 0 h_step_17786)
    (fun j => by simp [hψ, h_step_17786])
    (fun j k => aux_sym_6589 j _ fun β => h_step_10045 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (h_step_10045 β k)])
    (fun j k => by
      rw [hψ]
      simp only [h_step_48820, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ aux_sym_6703 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have h_step_38964 : ∀ k, S.1.symm (Finsupp.single (aux_sym_6703 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_step_53117 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, aux_sym_4786, h_step_53117]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_step_35753.symm, h_step_39840]
  · ext x
    simp only [aux_sym_4249.AuxNs4096.aux_sym_192, Submodule.mem_map, AuxNs889.aux_iff_lem_2005]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [h_step_38964, hT]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace AuxNs2972

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem aux_eq_lem_11881 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.aux_sym_1281 n E) x) (hx' : Cone (S.aux_sym_1281 n E) x') (hy : Cone (S.aux_sym_1281 n E') y)
    (hy' : Cone (S.aux_sym_1281 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  have sub := (S.aux_lem_5543 h₁).2
  have sub' := (S.aux_lem_5543 h₂).2
  exact (dist_eq_lem_155 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem aux_sym_9039 (hγ : aux_sym_8188 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b))
    (s' : AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n a') (S.aux_sym_215 γ n b')) :
    AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n (a + a')) (S.aux_sym_215 γ n (b + b')) := fun E E' hE => by
  have h_step_42058 := AuxNs4970.of_zmod_lem_22 hE κ
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 h_step_42058).1
  have m := fun {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) => S.aux_sym_1865 hγ hE
  rw [S.eq_of_nnreal_lem_528 hγ h₃, S.eq_of_nnreal_lem_528 hγ h₁, S.eq_of_nnreal_lem_528 hγ h₂,
      aux_eq_lem_11881 S h_step_42058 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    aux_eq_lem_11881 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem zmod_of_nnreal_lem_3 (hγ : aux_sym_8188 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, aux_sym_5807 a (k + i) ≤ aux_sym_5807 b k) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b) := by
  have single : ∀ (j : Fin n) t E, AuxNs2909 E →
      S.aux_sym_215 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.eq_of_nnreal_lem_56 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine AuxNs4970.of_nnreal_lem_295 (ι := Unit) i
    (P := fun A B => AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.aux_sym_215 γ n fun k => A ((), k))
      (S.aux_sym_215 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => aux_sym_9039 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.aux_lem_1866 γ _).trans (S.aux_lem_1866 γ _).symm)
  · have gen := (S.zmod_lem_141 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.aux_sym_478 hγ hE]
    exact (S.aux_lem_1866 γ E).trans (aux_sym_10020.eq_zero_of_nnreal_lem t).symm
  · exact ((S.zmod_lem_141 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem aux_lem_15607 (hγ : aux_sym_8188 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E a = (S.aux_sym_215 γ n (fun j => a (α, j)) (E α) ⊞₂ S.aux_sym_215 γ n (fun j => a (β, j))
        (E β)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase β) fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.eq_zero_of_zmod_lem_25 hE
  flat.finset_eq_lem_94 (u := fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.aux_sym_1865 hγ ((aux_iff_lem_1763.1 hE).1 δ) _)

end AuxNs2972

theorem aux_lem_24222 : AuxNs2972 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := of_measurable_lem_2 (p := p) hU.measurableSet hI
  have aux_sym_2698 : AuxNs2909 fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using AuxNs4970.aux_lem_19530 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [AuxNs2972.aux_lem_15607 S hγ aux_sym_2698 e, AuxNs2972.aux_lem_15607 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, AuxNs2972.zmod_of_nnreal_lem_3 S hγ i χ hl _ _ (AuxNs4970.aux_lem_21941 hE e)]
  refine congrArg _ (aux_eq_lem_11186 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096

namespace AuxNs3888

variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_lem_167 {A : Type} [Fintype A] (r : A → AuxNs265 p) (l : ℕ) :
    finsuppSumDef_2 r l = ∑ k, if aux_sym_6703 A k = l then r k else 0 := by
  unfold finsuppSumDef_2
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem aux_eq_zero_lem_237 {A : Type} [Fintype A] (r : A → AuxNs265 p) : finsuppSumDef_2 r 0 = 0 := by
  rw [sum_eq_lem_167]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : aux_sym_6703 A k ≠ 0 := by simp [aux_sym_6703]
  simp [this]

theorem aux_lem_24868 {A : Type} [Fintype A] (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) =
    r k := by
  rw [sum_eq_lem_167, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(aux_sym_6703 A).injective.ne hb]
  · simp

theorem aux_lem_18227 {A : Type} [Fintype A] (n : ℕ) (r r' : A → AuxNs265 p)
    (h : ∀ k, (p : AuxNs265 p) ^ n ∣ r k - r' k) : (finsuppSumDef_2 r).aux_decl_141 n (finsuppSumDef_2 r') := by
  intro l
  rw [sum_eq_lem_167, sum_eq_lem_167, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem of_matrix_lem_322 {A σ : Type} [Fintype A] {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w)
    (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  have aux_sym_8036 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp aux_sym_8036
  exact ⟨aux_sym_6703 A l, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end AuxNs3888

open AuxNs3888 in
theorem aux_lem_18114 : AuxNs3888 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_step_39849 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSumDef_2 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (aux_eq_zero_lem_237 _) (aux_eq_zero_lem_237 _) (of_matrix_lem_322 hw α) (by omega)
      (aux_lem_18227 _ _ _ (hc α))
  unfold nnrealFinsetDef_5
  simp only [h_step_39849]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1119

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_8772 {Γ : Type} (a b : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 (a * b) Z = aux_decl_574 a (aux_decl_574 b Z) :=
  rfl

theorem aux_eq_lem_12552 {m : ℕ} (v : AuxNs5926 p) : sumDef_236 (1 : aux_sym_2902 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : AuxNs265 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumDef_236
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [auxDef_546, aux_sym_253, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem aux_eq_zero_lem_237 {A : Type} [Fintype A] (r : A → AuxNs265 p) : finsuppSumDef_2 r 0 = 0 := by
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, aux_sym_6703]

theorem aux_lem_24868 {A : Type} [Fintype A] (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) =
    r k := by
  simp only [finsuppSumDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((aux_sym_6703 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem aux_eq_lem_4238 {A : Type} [Fintype A] (r : A → AuxNs265 p) (l : ℕ)
    (h : finsuppSumDef_2 r l ≠ 0) :
    ∃ k, aux_sym_6703 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, hl]

theorem of_matrix_lem_322 {A σ : Type} [Fintype A] {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w)
    (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  have aux_sym_8036 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  exact ⟨aux_sym_6703 A l, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end AuxNs1119

open AuxNs1119 in
theorem aux_lem_28766 : AuxNs1119 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_step_6258 R A σ _ _ _ Z w a g aux_sym_5944 hw
  have hZ' : AuxNs2909 (fun ω α => aux_decl_574 g (fun ω α => Z α ω) ω α) := aux_sym_5944.aux_decl_574 g
  have line : ∀ α (j : Fin (m + 1)), (g * aux_decl_333 m Z) • aux_sym_2222 R.hφ
      (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1)) =
      aux_decl_333 m (fun α => aux_decl_574 g (Z α)) • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_step_6258 R (aux_decl_333 m fun α => aux_decl_574 g (Z α)) (g * aux_decl_333 m Z) 1
        (finsuppSumDef_2 (w α))
      ((j : ℕ) + 1) (aux_eq_zero_lem_237 _) (of_matrix_lem_322 hw α) (by omega) rfl (aux_sym_1759 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := aux_eq_lem_4238 _ l hl
        rw [aux_eq_lem_8772, hC p m Z aux_sym_5944 k]
        exact (hC p m (fun α => aux_decl_574 g (Z α)) hZ' k).symm)
    rwa [aux_eq_lem_12552] at key
  unfold nnrealFinsetDef_5
  rw [smul_smul, aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  congr 1
  funext α
  rw [aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  congr 1
  funext j
  rw [smul_comm (g * aux_decl_333 m Z), smul_comm (aux_decl_333 m _), line α j]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
