import Proofs.Matrix.MatrixSubmoduleZmodEq3

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3798

theorem of_finset_lem_50 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (N : AuxNs5727 M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.AuxNs5301 (u α)) : N.AuxNs5301 (aux_sym_1256.aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.AuxNs5301 (u α)) → N.AuxNs5301 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.aux_sym_2786.aux_sym_5039 N.aux_sym_2786.aux_sym_5519 0
    | cons a l ih =>
      intro hl
      exact N.aux_sym_2786.aux_lem_29127 (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsupp_lem_66 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    AuxNs5223 (Finsupp.single a 1) (aux_decl_292 (aux_sym_253 c : aux_sym_7019 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => aux_decl_292 (aux_sym_253 c : aux_sym_7019 p m) i ⊓ finsuppDef_46 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Dg : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : AuxNs149 p (aux_sym_9676 U) lam)
include ok

private theorem aux_lem_17748 {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) =
        S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

end AuxNs3798

open AuxNs3798 in
theorem aux_lem_1867 : AuxNs3798 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_step_55918 a
  refine of_finset_lem_50 _ _ _ fun k _ => of_finset_lem_50 _ _ _ fun j _ =>
      (auxDef_1091 R h g (aux_sym_6703 A l)).aux_sym_2786.aux_sym_5039 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (aux_sym_9676 U) (m + 1) ((j : ℕ) + 1) (Z k) = aux_sym_3844.aux_decl_926 _ ((R.hφ.comp (W.fld_1840 h)) Unit)
      (R.X.act.aux_sym_4638 g (R.X.ζ (aux_decl_292 (aux_sym_253 (aux_sym_6703 A k)) ((j : ℕ) + 1)))) := by
    rw [← h_step_55918 k, ← aux_lem_17748 S ok _ h (aux_lem_20529 g _) hj, ← R.val _ (.inl (aux_lem_21026 _ _)),
      R.X.aux_sym_2144 g _ (.inl (aux_lem_21026 _ _)), aux_eq_lem_5195]
    rfl
  rw [e]
  refine (aux_sym_1256.aux_lem_13510 _ _).2 ((aux_sym_1256.aux_lem_13510 _ _).2 ?_)
  exact R.X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) (finsupp_lem_66 _ _ _)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2264

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

theorem eq_of_nnreal_lem_182 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202)
    (a : ℕ) :
    (auxDef_1091 R h 1 a).up = h • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ)
        (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m)) := by
  have one : aux_sym_2222 (R.X.act.aux_lem_29522 1) (R.X.aux_sym_1545 a).up = (R.X.aux_sym_1545 a).up :=
      aux_sym_6440.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← AuxNs2134.aux_eq_lem_13061, ← one]
  exact aux_sym_6440.ext (funext fun _ => rfl)

theorem eq_of_nnreal_lem_76 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202)
    (a : ℕ) :
    (auxDef_1091 R h 1 a).aux_sym_9054 = h • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : aux_sym_2902 p m) a) := by
  have one : aux_sym_2222 (R.X.act.aux_lem_29522 1) (R.X.aux_sym_1545 a).aux_sym_9054 = (R.X.aux_sym_1545 a).aux_sym_9054 :=
      aux_sym_6440.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (aux_lem_33376 1 a)), ← AuxNs2134.aux_eq_lem_3632, ← one]
  exact aux_sym_6440.ext (funext fun _ => rfl)

theorem of_nnreal_lem_436 [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι a} (S.aux_sym_10683 γ lam ι (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m))) := by
  rw [S.aux_eq_lem_9022 (Submodule.fg_span_singleton _)]
  refine (S.aux_eq_lem_5915 hγ (Submodule.fg_span_singleton _)).2.1.aux_sym_7447 fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show aux_sym_4243 ι v.1 ω = aux_sym_4243 ι v.1 ω'
  rw [← hc, aux_sym_4243, aux_sym_1256.aux_eq_lem_4425]
  exact congrArg (c * ·) (of_finset_lem_47 (Finset.mem_singleton_self _) e)

theorem of_finset_lem_226 {X : Type} [MulAction aux_sym_1256.auxDef_4947 X] {y : X} {n : aux_sym_247}
    (hy : aux_sym_1256.AuxNs6681 {n} y)
    (σ : Equiv.Perm aux_sym_247) (g : aux_sym_1256.auxDef_4947)
    (hg : ∀ I : Finset aux_sym_247, aux_sym_384.move g.1 (aux_sym_3124 I) = aux_sym_3124 (I.image σ) ∧
      aux_sym_384.move g.1 (aux_sym_90 I) = aux_sym_90 (I.image σ)) :
    aux_sym_1256.AuxNs6681 {σ n} (g • y) := by
  have hB : (aux_sym_1256.aux_sym_788.mk g {n}).aux_sym_7508 (g • y) := by
    show aux_sym_1256.AuxNs6681 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (aux_sym_1256.aux_sym_788.aux_iff_lem_860 (B := ⟨g, {n}⟩) (B' := aux_sym_1256.aux_sym_788.aux_decl_51 {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [aux_sym_1256.aux_sym_788.aux_sym_7508, aux_sym_1256.aux_sym_788.aux_decl_51] using this
  · show aux_sym_384.move g.1 (aux_sym_3124 {n}) = aux_sym_384.move (1 : aux_sym_1256.auxDef_4947).1 (aux_sym_3124 {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show aux_sym_384.move g.1 (aux_sym_90 {n}) = aux_sym_384.move (1 : aux_sym_1256.auxDef_4947).1 (aux_sym_90 {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end AuxNs2264

open AuxNs2264 in
theorem aux_lem_8217 : AuxNs2264 := by
  intro cs aux_sym_5985 aux_sym_4982 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' aux_sym_5944 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1)) := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)
  obtain ⟨I, hI⟩ := (aux_decl_333 m Z).2
  obtain ⟨I', hI'⟩ := (aux_decl_333 m Z').2
  set M := (I ∪ I').sup (fun n : aux_sym_247 => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have aux_sym_3399 : ∀ b, aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : aux_sym_247 => n.2) hb
    simp only [aux_sym_1256.aux_sym_225, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (aux_sym_6703 A) F
  have aux_sym_6302 : Function.Injective t := by
    have low : ∀ x, aux_sym_6703 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((aux_sym_6703 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := aux_sym_6703 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : aux_sym_247 → aux_sym_247 := fun n => (n.1, τ n.2)
  let I₀ : Finset aux_sym_247 := Finset.univ.image fun k => aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [aux_sym_6302 this]
  obtain ⟨σ, S₀, keep, h_step_56003, fix⟩ := AuxNs1985.finset_eq_lem_33 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k)) = aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [h_step_56003 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, aux_sym_8187⟩ := finset_eq_lem_144 σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : aux_sym_1256.auxDef_4947 := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, aux_sym_1256.aux_decl_574 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show aux_sym_4243 ι (aux_sym_253 (c k)) (g₀.symm ω) = aux_sym_4243 ι (aux_sym_253 (t k)) ω
    simp only [aux_sym_4243, aux_sym_253, aux_sym_1256.finsupp_eq_lem_8]
    show (((g₀.symm ω (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_step_13590 : ∀ {J : Finset aux_sym_247} {g : aux_sym_1256.auxDef_4947}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, aux_sym_1256.aux_decl_574 g (V b) = V b := fun aux_sym_5952 sub b =>
    aux_sym_1256.Renaming.eq_of_finset_lem_117 aux_sym_5952 (Finset.disjoint_singleton_right.2 fun h => aux_sym_3399 b (sub h))
      (of_finset_lem_47 (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1))), aux_sym_1256.AuxNs2909 (fun ω α => Y α ω) →
      (∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) →
      ∀ k, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (aux_sym_1256.aux_decl_574 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have aux_sym_4795 : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1))), aux_sym_1256.AuxNs2909 (fun ω α => Y α ω) →
      (∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) →
          aux_sym_1256.AuxNs2909 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (aux_sym_1256.AuxNs1767.aux_lem_1526 ι (1 : aux_sym_2902 p m) c).aux_decl_574 (aux_decl_333 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1)))
      (hY : aux_sym_1256.AuxNs2909 (fun ω α => Y α ω))
      (hc : ∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) (b : B),
      matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Y V) (.inr b)
        (auxDef_1091 R (aux_decl_333 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨aux_sym_4982 p W D S U lam m hU hUI ok R (Sum.elim Y V) (aux_decl_333 m Y * π) 1 (.inr b) (aux_sym_4795 Y hY hc) rfl
             (aux_sym_1759 _)
             (carry Y hY hc),
      tm cs aux_sym_5985 p W D S U lam m hU hUI ok R (Sum.elim Y V) (aux_decl_333 m Y * π) 1 (.inr b)
          (aux_sym_4795 Y hY hc) rfl (aux_sym_1759 _)
        (carry Y hY hc)⟩
  have hV := h_step_13590 hI Finset.subset_union_left
  have hV' := h_step_13590 hI' Finset.subset_union_right
  refine ⟨V, aux_sym_4795 Z aux_sym_5944 hV, aux_sym_4795 Z' hZ' hV', fun b => ⟨_, level Z aux_sym_5944 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset aux_sym_247} {g : aux_sym_1256.auxDef_4947}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      aux_sym_1256.AuxNs6681 {aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g aux_sym_5952 sub y hy
    rw [mul_smul]
    refine of_finset_lem_226 hy σ π aux_sym_8187 g J aux_sym_5952
        (Finset.disjoint_singleton_left.2 fun h => aux_sym_3399 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := of_nnreal_lem_436 S ok.pf lam ι m (c (.inr b))
  have aux_sym_9054 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine AuxNs5727.ext ?_ ?_
  · rw [eq_of_nnreal_lem_182, eq_of_nnreal_lem_182, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [eq_of_nnreal_lem_76, eq_of_nnreal_lem_76, move hI Finset.subset_union_left aux_sym_9054,
        move hI' Finset.subset_union_right aux_sym_9054]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs898

variable {p m : ℕ}

theorem sum_eq_of_zmod_lem_16 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → aux_sym_7019 p m) :
    aux_sym_4243 ι (∑ k, c k • u k) = fun ω => ∑ k, c k * aux_sym_4243 ι (u k) ω := by
  funext ω
  let L : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => aux_sym_4243 ι a ω
      map_add' := fun a b => congrFun (aux_sym_1256.aux_lem_32335 ι a b) ω
      map_smul' := fun r a => congrFun (aux_sym_1256.aux_eq_lem_4425 ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem aux_ne_zero_lem_238 {A : Type} [Fintype A] (k : A) : aux_sym_6703 A k ≠ 0 := by
  simp [aux_sym_6703]

theorem sum_eq_of_zmod_lem_6 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • aux_sym_253 (j k') : aux_sym_7019 p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, aux_sym_253, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sum_lem_32 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (aux_ne_zero_lem_238 k).symm]

theorem aux_eq_lem_11189 {a b : ℕ} (u : aux_sym_7019 p m) (h : b ≠ a) : (aux_sym_6009 a u).1 (aux_sym_253 b) = aux_sym_253 b := by
  rw [aux_eq_lem_14912]
  simp [h]

theorem aux_eq_lem_16017 {a : ℕ} {u : aux_sym_7019 p m} (h : u a = 1) : (aux_sym_6009 a u).1 (aux_sym_253 a) = u := by
  rw [aux_eq_lem_14912]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem aux_eq_lem_13104 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_192 (aux_sym_6009 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [aux_sym_192, Submodule.mem_map, aux_iff_lem_1533]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((aux_sym_6009 a u).1 x) a = 0
    rw [aux_eq_lem_14912]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (aux_sym_6009 a u).1 w = w; rw [aux_eq_lem_14912, hw, zero_smul, add_zero]⟩

theorem aux_eq_lem_1403 {a : ℕ} {u : aux_sym_7019 p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    aux_sym_192 (aux_sym_6009 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [aux_sym_192, Submodule.mem_map, aux_iff_lem_1533]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((aux_sym_6009 a u).1 x) 0 = 0
    rw [aux_eq_lem_14912]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(aux_sym_6009 a (-u)).1 w, ?_, ?_⟩
    · rw [aux_eq_lem_14912]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (aux_sym_6009 a u).1 ((aux_sym_6009 a (-u)).1 w) = w
      rw [aux_eq_lem_14912, aux_eq_lem_14912]
      simp

variable [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem eq_of_nnreal_lem_246 (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : aux_sym_7019 p m}
    (hu : auxDef_11798 u) :
    S.aux_sym_10683 γ lam ι (aux_sym_251 u) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι u) := by
  rw [show aux_sym_251 u = aux_decl_292 u (m + 1) from (aux_eq_lem_2083 u).symm, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 hγ hu le_rfl]

end AuxNs898

open AuxNs898 in
theorem aux_lem_10907 : AuxNs898 := by
  intro aux_sym_1164 move aux_sym_10934 h_step_27800 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : aux_sym_7019 p m := ∑ k, c k • aux_sym_253 (i k) with h_step_35170
  set v' : aux_sym_7019 p m := ∑ k, c k • aux_sym_253 (aux_sym_6703 A k) with h_step_12324
  have aux_sym_6589 : v (i l) = 1 := by rw [h_step_35170, sum_eq_of_zmod_lem_6, hc]
  have hv' : v' (aux_sym_6703 A l) = 1 := by rw [h_step_12324, sum_eq_of_zmod_lem_6, hc]
  have extend_apply : ∀ k, Function.extend (aux_sym_6703 A) (fun k => ι (i k)) id (aux_sym_6703 A k) =
      ι (i k) :=
    fun k => (aux_sym_6703 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : aux_sym_247 => (n.1, Function.extend (aux_sym_6703 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (aux_sym_6703 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [aux_sym_1256.aux_sym_225, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_step_5365, h_step_52940⟩ := AuxNs1985.finset_eq_lem_33 _ _ inj fun _ _ => rfl
  have h_step_46094 : ∀ k, σ (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (aux_sym_6703 A k)) =
      aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_step_5365 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_step_55918, happ, aux_sym_4717⟩ := finset_eq_lem_144 σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T h_step_52940
  let h : aux_sym_1256.auxDef_4947 := ⟨h₀, ⟨T, h_step_55918⟩⟩
  have h_step_18435 : ∀ k, aux_sym_1256.aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) =
      aux_sym_4243 ι (aux_sym_253 (i k)) := by
    intro k
    funext ω
    simp only [aux_sym_4243, aux_sym_253, aux_sym_1256.finsupp_eq_lem_8, aux_sym_1256.aux_decl_574, Function.comp_apply, aux_sym_1256.aux_sym_271,
      Function.Embedding.refl_apply]
    rw [← h_step_46094 k, ← happ (h₀.symm ω)]
    simp
  have aux_sym_4336 : aux_sym_1256.aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) v') = aux_sym_4243 ι v := by
    rw [h_step_12324, h_step_35170, sum_eq_of_zmod_lem_16, sum_eq_of_zmod_lem_16]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_step_18435 k]
    rfl
  set g : aux_sym_2902 p m := aux_sym_6009 (aux_sym_6703 A l) v'
  have hg0 : g.1 (aux_sym_253 0) = aux_sym_253 0 := aux_eq_lem_11189 v' (aux_ne_zero_lem_238 l).symm
  have hg1 : aux_sym_192 g (hyp 1 0) = hyp 1 0 :=
      aux_eq_lem_1403 (aux_ne_zero_lem_238 l) (by rw [h_step_12324]; exact sum_lem_32 c)
  have aux_sym_5944 : ∀ k, aux_sym_1256.aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) =
      Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l (aux_sym_4243 ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [aux_eq_lem_16017 hv', Function.update_self, aux_sym_4336]
    · rw [aux_eq_lem_11189 v' ((aux_sym_6703 A).injective.ne hk), Function.update_of_ne hk, h_step_18435 k]
  have h_step_18853 : aux_sym_1256.AuxNs2909 (fun ω α => Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l
      (aux_sym_4243 ι v) α ω) := by
    have := (aux_sym_1256.AuxNs1767.aux_lem_1526 (Function.Embedding.refl ℕ) g (aux_sym_6703 A)).aux_decl_574 h
    convert this using 1
    funext ω α
    rw [← aux_sym_5944 α]
    rfl
  refine ⟨auxDef_1091 R h g (aux_sym_6703 A l), ⟨aux_sym_10934 p W D S U lam m hU hI ok R _ h g l h_step_18853 hg0 hg1 aux_sym_5944,
    h_step_27800 aux_sym_1164 move p W D S U lam m hU hI ok R _ h g l h_step_18853 hg0 hg1 aux_sym_5944⟩, ?_, ?_⟩
  · change h • aux_sym_2222 R.hφ (R.X.a g • (R.X.aux_sym_1545 (aux_sym_6703 A l)).up) = _
    rw [AuxNs2134.aux_eq_lem_13061, R.X.aux_eq_lem_3935 g (.inl (Submodule.fg_span_singleton _)), aux_sym_251, aux_eq_lem_332,
        Set.image_singleton,
      aux_eq_lem_16017 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          eq_of_nnreal_lem_246 S ok.pf lam _ (aux_lem_21015 hv'),
      eq_of_nnreal_lem_246 S ok.pf lam _ (aux_lem_21015 aux_sym_6589),
          (S.aux_sym_10068 ok.pf le_rfl).eqv h _ (aux_lem_10788 (aux_lem_21015 hv')), aux_sym_4336]
  · change h • aux_sym_2222 R.hφ (R.X.a g • (R.X.aux_sym_1545 (aux_sym_6703 A l)).aux_sym_9054) = _
    have hneg : h • aux_sym_1256.finsetDef_215 W {aux_sym_6593 p m (Function.Embedding.refl ℕ) (aux_sym_6703 A l)} =
        aux_sym_1256.finsetDef_215 W {aux_sym_6593 p m ι (i l)} := by
      have e := aux_sym_1256.aux_sym_788.aux_eq_lem_13221 (W := W)
          (B := ⟨h, {aux_sym_6593 p m (Function.Embedding.refl ℕ) (aux_sym_6703 A l)}⟩)
        (B' := aux_sym_1256.aux_sym_788.aux_decl_51 {aux_sym_6593 p m ι (i l)}) (by
          show aux_sym_384.move h₀ (aux_sym_90 _) = aux_sym_384.move (1 : Equiv.Perm aux_sym_1797) (aux_sym_90 _)
          rw [(aux_sym_4717 _).2, Finset.image_singleton, aux_sym_384.aux_eq_lem_3549]
          exact congrArg (fun n => aux_sym_90 ({n} : Finset aux_sym_247)) (h_step_46094 l))
      simpa [aux_sym_1256.aux_sym_788.aux_sym_191, aux_sym_1256.aux_sym_788.aux_decl_51] using e
    rw [AuxNs2134.aux_eq_lem_3632, R.X.aux_eq_lem_3935 g (.inr (aux_lem_33376 1 _)), aux_eq_lem_13104,
        R.val _ (.inr (aux_lem_33376 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (aux_sym_6703 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, aux_sym_1256.aux_sym_5795, smul_comm h lam,
      (S.of_nnreal_lem_488 ok.pf lam (m + 1)).eqv h _ (aux_lem_10788 aux_lem_29658), h_step_18435 l, hneg]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
