module

public import Proofs.Matrix.MatrixZmodPrime40
public import Proofs.Finset.FinsetMod37
public import Proofs.Topology.SubgroupZmodPrimeLe2
public import Proofs.ZMod.ZmodPrimeFinset4
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureSubgroupFilter6
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Submodule.SubmoduleZmodPrime8

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs898

variable {p m : ℕ}

theorem sum_eq_of_zmod_lem_16 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → aux_sym_7019 p m) :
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
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, aux_sym_253, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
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

theorem eq_of_nnreal_lem_246 (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : aux_sym_7019 p m} (hu : auxDef_11798 u) :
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
  have extend_apply : ∀ k, Function.extend (aux_sym_6703 A) (fun k => ι (i k)) id (aux_sym_6703 A k) = ι (i k) :=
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
  have h_step_46094 : ∀ k, σ (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (aux_sym_6703 A k)) = aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_step_5365 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_step_55918, happ, aux_sym_4717⟩ := finset_eq_lem_144 σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T h_step_52940
  let h : aux_sym_1256.auxDef_4947 := ⟨h₀, ⟨T, h_step_55918⟩⟩
  have h_step_18435 : ∀ k, aux_sym_1256.aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 (i k)) := by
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
  have hg1 : aux_sym_192 g (hyp 1 0) = hyp 1 0 := aux_eq_lem_1403 (aux_ne_zero_lem_238 l) (by rw [h_step_12324]; exact sum_lem_32 c)
  have aux_sym_5944 : ∀ k, aux_sym_1256.aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) =
      Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l (aux_sym_4243 ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [aux_eq_lem_16017 hv', Function.update_self, aux_sym_4336]
    · rw [aux_eq_lem_11189 v' ((aux_sym_6703 A).injective.ne hk), Function.update_of_ne hk, h_step_18435 k]
  have h_step_18853 : aux_sym_1256.AuxNs2909 (fun ω α => Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l (aux_sym_4243 ι v) α ω) := by
    have := (aux_sym_1256.AuxNs1767.aux_lem_1526 (Function.Embedding.refl ℕ) g (aux_sym_6703 A)).aux_decl_574 h
    convert this using 1
    funext ω α
    rw [← aux_sym_5944 α]
    rfl
  refine ⟨auxDef_1091 R h g (aux_sym_6703 A l), ⟨aux_sym_10934 p W D S U lam m hU hI ok R _ h g l h_step_18853 hg0 hg1 aux_sym_5944,
    h_step_27800 aux_sym_1164 move p W D S U lam m hU hI ok R _ h g l h_step_18853 hg0 hg1 aux_sym_5944⟩, ?_, ?_⟩
  · change h • aux_sym_2222 R.hφ (R.X.a g • (R.X.aux_sym_1545 (aux_sym_6703 A l)).up) = _
    rw [AuxNs2134.aux_eq_lem_13061, R.X.aux_eq_lem_3935 g (.inl (Submodule.fg_span_singleton _)), aux_sym_251, aux_eq_lem_332, Set.image_singleton,
      aux_eq_lem_16017 hv', R.val _ (.inl (Submodule.fg_span_singleton _)), eq_of_nnreal_lem_246 S ok.pf lam _ (aux_lem_21015 hv'),
      eq_of_nnreal_lem_246 S ok.pf lam _ (aux_lem_21015 aux_sym_6589), (S.aux_sym_10068 ok.pf le_rfl).eqv h _ (aux_lem_10788 (aux_lem_21015 hv')), aux_sym_4336]
  · change h • aux_sym_2222 R.hφ (R.X.a g • (R.X.aux_sym_1545 (aux_sym_6703 A l)).aux_sym_9054) = _
    have hneg : h • aux_sym_1256.finsetDef_215 W {aux_sym_6593 p m (Function.Embedding.refl ℕ) (aux_sym_6703 A l)} =
        aux_sym_1256.finsetDef_215 W {aux_sym_6593 p m ι (i l)} := by
      have e := aux_sym_1256.aux_sym_788.aux_eq_lem_13221 (W := W) (B := ⟨h, {aux_sym_6593 p m (Function.Embedding.refl ℕ) (aux_sym_6703 A l)}⟩)
        (B' := aux_sym_1256.aux_sym_788.aux_decl_51 {aux_sym_6593 p m ι (i l)}) (by
          show aux_sym_384.move h₀ (aux_sym_90 _) = aux_sym_384.move (1 : Equiv.Perm aux_sym_1797) (aux_sym_90 _)
          rw [(aux_sym_4717 _).2, Finset.image_singleton, aux_sym_384.aux_eq_lem_3549]
          exact congrArg (fun n => aux_sym_90 ({n} : Finset aux_sym_247)) (h_step_46094 l))
      simpa [aux_sym_1256.aux_sym_788.aux_sym_191, aux_sym_1256.aux_sym_788.aux_decl_51] using e
    rw [AuxNs2134.aux_eq_lem_3632, R.X.aux_eq_lem_3935 g (.inr (aux_lem_33376 1 _)), aux_eq_lem_13104, R.val _ (.inr (aux_lem_33376 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (aux_sym_6703 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, aux_sym_1256.aux_sym_5795, smul_comm h lam,
      (S.of_nnreal_lem_488 ok.pf lam (m + 1)).eqv h _ (aux_lem_10788 aux_lem_29658), h_step_18435 l, hneg]

end aux_sym_10207.AuxNs2450.AuxNs4129
