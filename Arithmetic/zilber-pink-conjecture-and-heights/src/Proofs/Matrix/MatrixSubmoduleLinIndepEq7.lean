module

public import Proofs.Topology.SubgroupZmodPrimeLe3

import Proofs.Finset.NnrealFinsetCardEq5
import Proofs.Measure.MeasureFilterNnreal14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_mem_lem_1470 aux_lem_30302 eq_of_finset_lem_289 of_matrix_zmod_lem_18)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (AuxNs3828)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828 (aux_eq_lem_7357)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : aux_sym_2902 p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_11449 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : aux_sym_1797) :
    aux_sym_198 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => aux_sym_271 q (ι l) ω) a := rfl

theorem lin_indep_finsupp_of_finset_lem {R : Type} [CommRing R] (g : AuxNs4788 R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem matrix_lem_41 {R : Type} [CommRing R] [Nontrivial R] {g g' : AuxNs4788 R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have aux_sym_6589 : LinearIndependent R v := lin_indep_finsupp_of_finset_lem g s
  have hv' : LinearIndependent R v' := lin_indep_finsupp_of_finset_lem g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span aux_sym_6589
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem submodule_zmod_lem_5 (hg : AuxNs4788.AuxStruct101 g d) : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 (1 : aux_sym_2902 p j) '' Finset.range d) := by
  have himage : ∀ g' : aux_sym_2902 p j, aux_sym_53 g' '' ↑(Finset.range d) =
      (g' : aux_sym_7019 p j ≃ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : aux_sym_7019 p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : aux_sym_7019 p j ≃ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : aux_sym_7019 p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v aux_sym_6589 => le ⟨v, aux_sym_6589, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : aux_sym_7019 p j ≃ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : aux_sym_2902 p j) : aux_sym_7019 p j ≃ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v aux_sym_6589 => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, aux_sym_6589⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem of_submodule_zmod_lem {a : aux_sym_7019 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s)) :
    auxDef_10189 (aux_sym_198 _ ι a) fun ω (l : s) => aux_sym_7649 ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [aux_lem_11449]
  | add a b _ _ ha hb => simp only [aux_lem_11449, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [aux_lem_11449, map_smul] at ha ⊢; rw [ha]

theorem aux_lem_12961 {R : Type} [CommRing R] [Fintype R] {E : σ → aux_sym_1797 → R} (hE : AuxNs2909 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : AuxNs2909 fun ω α => aux_sym_378 (M α) E ω := by
  have := hM.invertible
  have h_step_55675 : (fun ω α => aux_sym_378 (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [aux_sym_378, Matrix.mulVec, dotProduct]
  rw [h_step_55675]
  exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE _

theorem aux_lem_21941 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → aux_sym_1797 → R}
    (hE : AuxNs2909 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : AuxNs2909 (aux_sym_352 (E a) (E b)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure aux_sym_8530 (x : aux_sym_6687 W (j + 1)) (m : ℝ) : Prop where
  aux_sym_2841 : AuxStruct273 x
  flat : Le x x
  aux_sym_10656 : Le x (aux_sym_9505 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, AuxNs2909 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : aux_sym_6687 W (j + 1)) (g : aux_sym_2902 p j)
    (s : Finset ℕ) : W.M.F := aux_sym_4518 s fun l => x (aux_sym_7649 ι g l)

variable {x y : aux_sym_6687 W (j + 1)} {m : ℝ}

theorem aux_eq_lem_12495 (hx : Eqv x) (g' : aux_sym_2902 p j) : aux_sym_7793 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold AuxNs1767.V
  rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun l _ => ?_
  rw [hx _ _ (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_3304 ι g l), aux_sym_4249.aux_sym_1256.AuxNs1767.aux_eq_lem_16504]

theorem finset_lem_77 (hx : Eqv x) (hg : AuxNs4788.AuxStruct101 g d) : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold AuxNs1767.V
  rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun l hl => ?_
  rw [hx _ _ (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_3304 ι g l)]
  congr 1
  exact aux_sym_4249.aux_sym_1256.Renaming.eq_of_finset_lem_117 hσ hdisj.symm
    (aux_sym_4249.aux_sym_1256.of_zmod_finset_lem_26 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem aux_lem_13615 {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) :
    aux_sym_8530 (G.up (j + 1)) (j * aux_sym_197 η) :=
  let ⟨aux_sym_2841, flat, aux_sym_3896, unit, mass, _⟩ := aux_sym_4249.aux_sym_1256.aux_sym_8606.zmod_lt_lem_8 h hG (Nat.le_succ j)
  ⟨aux_sym_2841, flat, aux_sym_3896, unit, mass⟩

theorem aux_lem_3230 (hx : AuxStruct273 x) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y :=
  aux_mem_lem_1470 (aux_iff_lem_1763.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.aux_sym_3123 _ ((aux_iff_lem_1763.1 hE).1 α), Eqv.aux_sym_35 hx.eqv ((aux_iff_lem_1763.1 hE).1 α)⟩

private theorem aux_lem_2530 {Γ : Type} [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    AuxNs2909 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (aux_lem_18682 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem sum_eq_of_zmod_lem_13 {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    aux_sym_198 q ι (∑ β, c β • a β) = aux_sym_378 c fun β => aux_sym_198 q ι (a β) := by
  funext ω
  simp only [aux_lem_11449, map_sum, map_smul, aux_sym_378, smul_eq_mul]

private theorem aux_sym_2283 {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → aux_sym_1797 → R)
    (a : σ) (r : σ → R) :
    (fun α => aux_sym_378 (M.updateRow a r α) E) = Function.update (fun α => aux_sym_378 (M α) E) a (aux_sym_378 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem local_ring_zmod_of_prime_lem (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have aux_sym_1515 : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact aux_sym_1515 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem eq_of_zmod_prime_lem_16 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}
    {j : ℕ} {x : aux_sym_6687 W (j + 1)} {m : ℝ} (hx : AuxNs1767.aux_sym_8530 x m) {A B : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hAB : AuxNs2909 (aux_sym_352 A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    aux_sym_10020.box (x fun ω => A ω + u * B ω) (x B) = aux_sym_10020.box (x A) (x B) := by
  have hB : AuxNs2909 B := (aux_sym_4249.aux_sym_1256.aux_sym_3104.1 hAB).2.1
  have h_step_39521 : AuxNs2909 (aux_sym_352 A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (aux_lem_18682 ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) h_step_39521
  rwa [hx.unit u B hB] at key

private theorem eq_of_zmod_prime_lem_17 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}
    {j : ℕ} {x : aux_sym_6687 W (j + 1)} {m : ℝ} (hx : AuxNs1767.aux_sym_8530 x m) {A B : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hAB : AuxNs2909 (aux_sym_352 A B)) (c : ZMod (p ^ (j + 1))) :
    aux_sym_10020.box (x fun ω => A ω + c * B ω) (x B) = aux_sym_10020.box (x A) (x B) := by
  have := local_ring_zmod_of_prime_lem p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact eq_of_zmod_prime_lem_16 hx hAB u
  · have hAB' : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) B) := aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_15142 hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have aux_sym_3753 : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, eq_of_zmod_prime_lem_16 hx hAB' (-u), aux_sym_3753, eq_of_zmod_prime_lem_16 hx hAB 1]

theorem aux_eq_lem_9184 (hx : aux_sym_8530 x m) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (aux_sym_4518 Finset.univ fun α => x (aux_sym_378 (M α) E)) = aux_sym_4518 Finset.univ fun α => x (E α) := by
  have h_step_35207 : ∀ F : σ → aux_sym_1797 → ZMod (p ^ (j + 1)), (AuxNs2909 fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (aux_sym_4518 Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ aux_sym_4518 ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := aux_lem_3230 hx.aux_sym_2841 hF
      aux_sym_7945.AuxNs3828.aux_eq_lem_7357 ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (AuxNs2909 fun ω α => aux_sym_378 (N α) E ω) ∧
      (aux_sym_4518 Finset.univ fun α => x (aux_sym_378 (N α) E)) = aux_sym_4518 Finset.univ fun α => x (E α)
  have aux_sym_8187 : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have aux_sym_10077 : ∀ α, aux_sym_378 ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => aux_sym_378 (N α) E) l (fun ω => β * aux_sym_378 (N l) E ω) α := by
        intro α; rw [congrFun (aux_sym_2283 N E l _) α]; congr 1
        funext ω; simp [aux_sym_378, Finset.mul_sum, mul_assoc]
      simp only [P, aux_sym_10077]
      refine ⟨aux_lem_2530 hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (aux_eq_lem_11186 fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((aux_iff_lem_1763.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => aux_sym_378 (N α) E
      have aux_sym_10077 : ∀ α, aux_sym_378 ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (aux_sym_2283 N E l _) α]; congr 1
        funext ω; simp [F, aux_sym_378, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : AuxNs2909 fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        aux_lem_2530 hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, aux_sym_10077]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [h_step_35207 _ hU l l' hll,
        h_step_35207 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        eq_of_zmod_prime_lem_17 hx (aux_lem_21941 hN.1 hll) c]
      congr 1
      refine aux_eq_lem_11186 fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have aux_sym_3753 : ∀ α, aux_sym_378 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [aux_sym_378, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [aux_sym_3753] using hE, by simp only [aux_sym_3753]⟩
  exact (of_matrix_zmod_lem_18 (n := j) ∅ P hP1 aux_sym_8187.1
      (fun N l l' h _ hN => by simpa using aux_sym_8187.2 N l l' 1 h hN)
    (fun N l l' h hN => aux_sym_8187.2 N l l' _ h hN) M hM (by simp)).2

theorem mem_of_finset_lem_50 (hx : AuxStruct273 x) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ l ∈ s, x (aux_sym_7649 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y := by
  have hU := aux_sym_4249.aux_sym_1256.AuxNs1767.of_finset_lem_372 ι g s
  obtain ⟨K, hK, hmem, hN⟩ := aux_sym_4249.aux_sym_1256.aux_mem_lem_1470 (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763.1 hU).2
    (x := fun l : s => x (AuxNs1767.aux_sym_7649 ι g l)) fun l =>
      ⟨hx.aux_sym_3123 _ (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_3304 ι g l),
        aux_sym_4249.aux_sym_1256.Eqv.aux_sym_35 hx.eqv (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_3304 ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem eq_of_submodule_zmod_lem_7 (hx : aux_sym_8530 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (aux_sym_53 g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, aux_sym_10077⟩ := matrix_lem_41 e
  have coe : ∀ (K : Set W.M.F), AuxNs938 K → ∀ (g : aux_sym_2902 p j) (t : Finset ℕ),
      (∀ l ∈ t, x (aux_sym_7649 ι g l) ∈ K) →
      (aux_sym_4518 t fun l => x (aux_sym_7649 ι g l)) = aux_sym_4518 Finset.univ fun l : t => x (aux_sym_7649 ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.eq_of_finset_lem_98 _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := mem_of_finset_lem_50 hx.aux_sym_2841 ι g s
  obtain ⟨K', hK', h_step_25680, -⟩ := mem_of_finset_lem_50 hx.aux_sym_2841 ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' h_step_25680]
  have aux_sym_5060 : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← aux_sym_5060, hK'.eq_of_finset_lem_98 i.toEmbedding (u := fun l : s' => x (aux_sym_7649 ι g' l)) fun l _ =>
      h_step_25680 _ (i l).2]
  have hE : ∀ α : s, aux_sym_7649 ι g' ↑(i α) = aux_sym_378 (M α) fun β : s => aux_sym_7649 ι g ↑β := by
    intro α
    show aux_sym_198 _ ι ((g' : aux_sym_7019 p j ≃ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [aux_sym_10077 α, sum_eq_of_zmod_lem_13]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (aux_eq_lem_9184 hx (of_finset_lem_372 ι g s) hM).symm

theorem finset_eq_lem_96 (hx : aux_sym_8530 x m) (hg : AuxNs4788.AuxStruct101 g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact aux_sym_4249.aux_sym_1256.AuxNs1767.eq_of_submodule_zmod_lem_7 hx (aux_sym_4249.aux_sym_1256.AuxNs1767.submodule_zmod_lem_5 hg).symm

theorem aux_lem_15733 (hx : AuxStruct273 x) : AuxNs3846 (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := aux_sym_4249.aux_sym_1256.AuxNs1767.mem_of_finset_lem_50 hx ι g s
  hN _ (aux_sym_4249.aux_sym_1256.AuxNs5943.aux_sym_4518 ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem aux_mem_lem_2717 (hx : Eqv x) : V ι x g s ∈ aux_sym_5188 W ι g := by
  exact AuxNs5943.aux_sym_4518 aux_lem_12716 fun l _ => aux_mem_lem_1359 (Eqv.aux_sym_35 hx (aux_lem_3304 ι g l))

theorem aux_eq_lem_14230 (hx : AuxStruct273 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : aux_sym_34 (aux_sym_7649 ι g i) u) :
    aux_sym_6129 (V ι x g s) u = aux_sym_6129 (x (aux_sym_7649 ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := mem_of_finset_lem_50 hx ι g s
  set f : ℕ → W.M.F := fun l => x (aux_sym_7649 ι g l)
  set Z := fun ω (l : s.erase i) => aux_sym_7649 ι g l ω
  have hfix : ∀ l, aux_sym_34 (aux_sym_7649 ι g l) (f l) := fun l => Eqv.aux_sym_35 hx.eqv (aux_lem_3304 ι g l)
  have h_step_26629 : auxDef_10189 (aux_sym_7649 ι g i) fun ω (l : ({i} : Finset ℕ)) => aux_sym_7649 ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have h_step_12352 : AuxNs3846 (aux_sym_4518 (s.erase i) f) :=
    hN _ (AuxNs5943.aux_sym_4518 ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (dist_eq_lem_155 (Z := Z) (of_finset_lem_306 ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    h_step_12352 (fun _ _ => (aux_eq_zero_lem_1076 _).le) (by rwa [aux_sym_10020.aux_sym_4274])
    (AuxNs5943.aux_sym_4518 (aux_lem_5172 Z).1 fun l hl => aux_sym_34.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (aux_lem_5172 Z).1.zero (aux_sym_34.mono (hfix i) h_step_26629) (aux_sym_34.mono hu h_step_26629)).2.1
  have hV : V ι x g s = f i ⊞₂ aux_sym_4518 (s.erase i) f := by
    change aux_sym_4518 s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact eq_of_finset_lem_289 hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, aux_sym_10020.aux_sym_7494]
  simpa [aux_sym_10020.aux_sym_3680, aux_sym_10020.aux_eq_zero_lem_235] using key

theorem sum_eq_lem_106 (hx : aux_sym_8530 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    aux_sym_6129 (V ι x g s) (aux_sym_318 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(aux_sym_4249.aux_sym_1256.AuxNs1767.sum_lem_153 ι g β).aux_sym_4277 _ (aux_mem_lem_2717 hx.aux_sym_2841.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_3304 ι g l
  rw [aux_sym_4249.aux_sym_1256.aux_sym_788.Is.top (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_8596 ι g l),
    aux_sym_4249.aux_sym_1256.AuxNs1767.aux_eq_lem_14230 hx.aux_sym_2841 (hβ hl) (aux_sym_4249.aux_sym_1256.aux_sym_9660 hu.1),
        aux_sym_10020.aux_sym_876, hx.mass _ hu]

theorem finsupp_sum_eq_lem_19 : aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (aux_sym_9505 W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold aux_sym_318 V; rw [hs]
  refine aux_eq_lem_11186 fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := finsupp_eq_of_nnreal_lem_2 (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, finsupp_eq_lem_135] at h2
  rw [h1, h2]

theorem aux_eq_lem_3692 (hx : AuxStruct273 x) (hy : AuxStruct273 y) {A B : ℕ → aux_sym_1797 → ZMod (p ^ (j + 1))}
    (h : AuxNs2909 (aux_sym_352 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (aux_sym_4518 s fun l => x (A l)) ⊞₂ (aux_sym_4518 s fun l => y (B l)) = aux_sym_4518 s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → aux_sym_1797 → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have aux_sym_5944 : AuxNs2909 fun ω i => Z i ω := by
    have := h.comp (aux_lem_18682 (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨aux_sym_1266, h_step_12450⟩ := aux_iff_lem_1763.1 aux_sym_5944
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_12450 (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.aux_sym_3123 _ (aux_sym_1266 (.inl l)), Eqv.aux_sym_35 hx.eqv (aux_sym_1266 (.inl l))⟩
    | inr l => exact ⟨hy.aux_sym_3123 _ (aux_sym_1266 (.inr l)), Eqv.aux_sym_35 hy.eqv (aux_sym_1266 (.inr l))⟩
  exact (hK.aux_sym_8544 (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem finset_lem_70 (hx : aux_sym_8530 x m) {τ : auxDef_4947} (hτ : AuxNs1085 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V aux_sym_5913 x 1 (Finset.range d) ⊞₂ aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) =
      V auxDef_6369 x 1 (Finset.range d) ⊞₂ aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have h_step_26105 : ∀ (ι : ℕ ↪ ℕ) l, aux_sym_7649 ι (1 : aux_sym_2902 p j) l = aux_sym_271 (p ^ (j + 1)) (ι l) := fun ι l =>
      finsupp_eq_lem_8 ι l
  have hF : aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) = V aux_sym_5913 (aux_sym_9505 W : aux_sym_6687 W (j + 1)) (1 : aux_sym_2902 p j)
      (Finset.range d) := by
    rw [← finsupp_sum_eq_lem_19, (finset_finsupp_eq_lem_3 one).1]
  have h_step_24352 := aux_lem_5798 (of_finset_lem_44 (aux_le_lem_115 p j) (Finset.range d))
  have h_step_3883 := aux_lem_15142 h_step_24352
  rw [hF]
  unfold V
  rw [eq_of_finset_lem_52, aux_eq_lem_11186 fun l hl => by
    rw [hx.aux_sym_2841.eqv τ _ (aux_lem_3304 aux_sym_5913 1 l), h_step_26105, (hτ.2 l hl).1,
      show (fun ω => aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l) ω + aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l) ω) =
        fun ω => aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l) ω + aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [h_step_26105]
  rw [aux_eq_lem_3692 hx.aux_sym_2841 aux_lem_8376 (A := fun l ω => aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l) ω + aux_sym_271
      (p ^ (j + 1)) (aux_sym_5913 l) ω)
      (B := fun l => aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l)) h_step_3883,
    aux_eq_lem_3692 hx.aux_sym_2841 aux_lem_8376 (A := fun l => aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l))
        (B := fun l => aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l)) h_step_24352]
  refine aux_eq_lem_11186 fun l hl => hx.aux_sym_10656 _ _ ?_
  exact h_step_24352.comp (aux_lem_30302 ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
