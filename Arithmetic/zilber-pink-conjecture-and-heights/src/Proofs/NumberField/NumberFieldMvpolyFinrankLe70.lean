import Proofs.MvPolynomial.MvpolyPolySubmoduleEqZero5
import Proofs.NumberField.NumberFieldMvpolyFinrank40

set_option autoImplicit false
noncomputable section
namespace AuxNs893.A
open aux_sym_9078 MvPolynomial aux_sym_3620 aux_sym_3620.U.AuxNs6788
open aux_sym_2832.aux_sym_7288 (ht aux_sym_638)

theorem i_union_le_lem_8 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (aux_sym_5944 : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, aux_sym_6612, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ aux_sym_6612 h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two aux_sym_5944 _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at aux_sym_10106
  nlinarith

theorem aux_sym_6599.aux_sym_233 {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : aux_sym_6599 a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem aux_sym_6599.aux_decl_83 {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : aux_sym_6599 a d H) (t : ℕ) :
    aux_sym_6599 (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem of_mvpoly_subfield_lem_4 {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : AuxNs2430 R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    AuxNs6792 Y θ K R (AuxNs473 Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [AuxNs473, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (aux_sym_7717.mvpoly_le_of_complex_norm_lem (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : aux_sym_4831) (ext : aux_sym_3096.auxDef_10730) : auxDef_12427 := by
  intro A κ _ Y θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ R c aux_sym_1403 hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, aux_sym_6544, -, aux_sym_9071, aux_sym_9878⟩ := fx.fld_1254 A Y _ (fx.fld_1818 _ _ _ _ _ aux_sym_1403).1
  obtain ⟨⟨-, aux_sym_4919⟩, aux_sym_838, -⟩ := fx.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_1403 hS
  have aux_sym_4055 : IsAlgClosed F.aux_sym_4014 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.aux_sym_4014 : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have aux_sym_5730 := (hS.sub Y hS.top).2
  have aux_sym_6635 : ∀ {W S}, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S → F.aux_sym_3781 Y (F.aux_sym_4243 θ) aux_sym_1043 W = F.dim Y (F.aux_sym_4243 θ) S - F.dim Y (F.aux_sym_4243 θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ F.dim Y (F.aux_sym_4243 θ) S = n} (F.dim Y (F.aux_sym_4243 θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact aux_sym_9071 _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.aux_sym_3781, this.csInf_eq]
  have aux_sym_7187 : ∀ {W T}, F.auxDef_14139 Y (F.aux_sym_4243 θ) W → aux_sym_1043 T → W ⊆ T →
      F.aux_sym_3781 Y (F.aux_sym_4243 θ) aux_sym_1043 W ≤ F.dim Y (F.aux_sym_4243 θ) T - F.dim Y (F.aux_sym_4243 θ) W := fun a b c => by
    obtain ⟨S, h⟩ := aux_sym_4919 _ a
    have := aux_sym_9071 _ _ (h.2 ⟨b, c⟩)
    rw [aux_sym_6635 h]; omega
  have aux_sym_7269 : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.auxDef_14139 Y (F.aux_sym_4243 θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have aux_sym_2926 : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.aux_sym_4243 θ) W = n} := ⟨F.dim Y (F.aux_sym_4243 θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact aux_sym_9071 _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) aux_sym_2926
      exact ⟨W', w, fun W'' a b => ((aux_sym_9878 _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup aux_sym_2926 ⟨_, a, rfl⟩)⟩
  have h_step_19574 : ∀ {V W S}, F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W → IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S → aux_sym_7783 Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have aux_sym_5336 := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have aux_sym_5555 := aux_sym_7187 a.1 l.1.1 fun _ m => (a.2 m).2
      have aux_sym_3657 := (aux_sym_9878 _ h.1).2 _ a.1 ⟨b, z⟩
      rw [aux_sym_6635 l] at aux_sym_5336; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have aux_sym_5270 := aux_le_lem_9040 (Fintype.card κ)
  have hE := card_lem_120 fx aux_sym_1403 (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have aux_sym_6869 : Le 5 c (aux_sym_2730 (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .aux_sym_373 (Le.mul (Le.add (.aux_decl_256 this) .aux_sym_373) (Le.add (.aux_decl_256 this) .aux_sym_373)))
      (Le.pow (Le.add (.aux_decl_256 this) .aux_sym_373) .aux_sym_373)
  have aux_sym_1945 := fun W => @aux_sym_1960 A κ _ Y θ 𝒯 fx aux_sym_1403 W
  have co := fun δ => @aux_lem_32065 A κ _ Y θ 𝒯 fx aux_sym_1403 _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext aux_sym_1403 aux_sym_5730 W
  obtain ⟨β, h_step_33307, h_step_39726, h_step_6302⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ aux_sym_2730 (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.aux_decl_256 le_rfl) .aux_sym_373) (.aux_decl_256 le_rfl)) aux_sym_6869.mono) .aux_sym_373)
      (Le.add (.aux_decl_256 le_rfl) .aux_sym_373), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ aux_sym_2730 (Fintype.card κ) = b at co h_step_39726
  generalize aux_sym_2730 (Fintype.card κ) = k at aux_sym_5270 aux_sym_6869 aux_sym_1945 co sl
  have aux_sym_5336 : k ≠ 0 := by rintro rfl; simp at aux_sym_5270
  have aux_sym_7533 : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow aux_sym_5336 _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have aux_sym_2014 : ∀ {V}, AuxNs6792 Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | aux_sym_1043 S ∧ AuxStruct232 S N}, {W | aux_sym_7783 Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.auxDef_14139 Y (F.aux_sym_4243 θ) W ∧ AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := aux_sym_7533 u.1
    have h := fun T (h : T ∈ {S | aux_sym_1043 S ∧ AuxStruct232 S N}) => co _ (by omega) (by omega) (aux_lem_25890 (aux_sym_3433 hV (by omega))
      (aux_sym_1945 T (hS.sub T h.1).1 (by omega) (AuxNs6861.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (aux_sym_6544 _ (n1 _ _ (hV.aux_decl_184 subset_rfl) (hS.sub T h.1).1.1)).1,
      (i_union_le_lem_8 (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), AuxNs2430 R 𝒢 → ∀ a d (H : ℝ), aux_sym_6599 a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' AuxNs473 Y θ 𝒢 a)) < i → ∀ W S, F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 (AuxNs473 Y θ 𝒢 a) W →
      IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ AuxStruct232 S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have aux_sym_8426 := aux_sym_6599.aux_sym_233 ha
    have h_step_18614 : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.aux_sym_4243 θ) W = 0 ∨ ∃ w, F.dim Y (F.aux_sym_4243 θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (of_mvpoly_subfield_lem_4 (Y := Y) (θ := θ) h𝒢 F.aux_sym_4014 fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).aux_decl_184 subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.fld_1557 _ _ _ _ _ aux_sym_1403).1 W _ hW.1 qc
      have aux_sym_9633 := (hg hp).1
      obtain ⟨l1, aux_sym_1247⟩ := (fx.fld_1557 _ _ _ _ _ aux_sym_1403).2 aux_sym_5730 _ aux_sym_4055 p aux_sym_9633
      obtain ⟨aux_sym_2187, aux_sym_3490⟩ := aux_sym_838 _ aux_sym_4055 p aux_sym_9633
      have e : W = F.aux_decl_367 Y θ F.aux_sym_4014 p := by_contra fun z => by
        have aux_sym_5336 := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have aux_sym_5555 := (aux_sym_9878 _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [aux_sym_3490 W hp hg, aux_sym_3490 _ (hg hp) subset_rfl] at aux_sym_5336; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p aux_sym_9633).1.1, hg.trans aux_sym_2187⟩).antisymm ((hS.least p aux_sym_9633).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨aux_sym_2248 (h𝒢 F m).1 (aux_le_lem_6896 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [aux_sym_638, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((aux_sym_1247 i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩
          obtain ⟨U, u1, aux_sym_8753⟩ := (aux_sym_6544 _ (n1 _ _ hW.1.1 aux_sym_3055.1)).2.le ⟨hp, aux_sym_2416⟩
          have aux_sym_10939 : W ⊆ U := by_contra fun z => by
            have := (aux_sym_9878 _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have aux_sym_5336 := hW.2.2 W' aux_sym_3055 ⟨fun _ m => (u1.1.2 (aux_sym_10939 m)).2, fun z => by have := aux_sym_9071 _ _ z; omega⟩ aux_sym_9490
          obtain ⟨q, hq, hg'⟩ := (fx.fld_1557 _ _ _ _ _ aux_sym_1403).1 W' _ aux_sym_3055 qc
          have := h_step_39768 q hq
          rw [aux_sym_3490 W hp hg, (aux_sym_838 _ aux_sym_4055 q (hg' hq).1).2 W' hq hg'] at aux_sym_5336; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : AuxNs6792 Y θ Set.univ R (AuxNs473 Y θ 𝒢 a) := of_mvpoly_subfield_lem_4 h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have aux_sym_10903 := Nat.find_spec (ex S hl.1.1)
    have aux_sym_6281 : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ AuxStruct232 S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt aux_sym_10903 aux_sym_6281
    have aux_sym_8367 := solve (a := c * (k * k * k * k * 4)) (β := β) aux_sym_8426 (Nat.pow_pos (n := 3 ^ i) h_step_18614) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_2014 hV x
    have u0 := (ub x).1
    have aux_sym_6360 : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 aux_sym_2616 u0 aux_sym_6360
    have aux_sym_8753 := aux_sym_7533 (aux_sym_7533 u0)
    have aux_sym_10939 := aux_sym_7533 aux_sym_8753
    have aux_sym_4404 := (aux_sym_2616 W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, aux_sym_10903⟩, h_step_19574 hW hl⟩)).2
    obtain ⟨c₀, c₁, aux_sym_8494, aux_sym_8407, aux_sym_6691⟩ := sl W hW.1 hw (by omega) (hw ▸ aux_sym_4404)
    set 𝒞 := ⋃ T ∈ {S | aux_sym_1043 S ∧ AuxStruct232 S x}, {W | aux_sym_7783 Y θ (AuxNs473 Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have aux_sym_10729 : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | aux_sym_7783 Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (aux_sym_6544 _ (n1 _ _ hW.1.1 (aux_sym_2616 _ m).1.1)).1
    have g2 := i_union_le_lem_8 f1 (fun Y' => {U | aux_sym_7783 Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (aux_lem_25890 (aux_sym_1945 W hW.1 (by omega) aux_sym_4404) (aux_sym_1945 Y' (aux_sym_2616 _ m).1 (by omega) (aux_sym_2616 _ m).2))).1
    have aux_sym_8244 := i_union_le_lem_8 g1 B fun U _ => (Set.ncard_le_one (aux_sym_10729 U).finite).2 fun a h b h' => aux_sym_10729 U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow aux_sym_5336 _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow aux_sym_5336 _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow aux_sym_5336 _).trans (Nat.le_self_pow aux_sym_5336 _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace aux_sym_8407 := aux_sym_8407.trans v1
    have aux_sym_5719 : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 aux_sym_8407 aux_sym_5719 aux_sym_6360
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := aux_sym_8494 ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | aux_sym_7783 Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add aux_sym_8407 (aux_sym_8244.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (aux_sym_8494.finite_toSet.union (g1.biUnion fun U _ => (aux_sym_10729 U).finite))
    obtain ⟨⟨q, aux_sym_1323, aux_sym_1492⟩, aux_sym_5404⟩ := aux_sym_6691 t
    obtain ⟨W₁, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_5404 fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ AuxNs473 Y θ 𝒢' (Fin.cons t a) ↔ p ∈ AuxNs473 Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [AuxNs473, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : AuxNs2430 R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨aux_sym_2248 (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩, aux_sym_2799⟩ := aux_sym_7269 (fun U => F.auxDef_14139 Y (F.aux_sym_4243 θ) U ∧ U ⊆ AuxNs473 Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.aux_sym_3781 Y (F.aux_sym_4243 θ) aux_sym_1043 U ≤ F.aux_sym_3781 Y (F.aux_sym_4243 θ) aux_sym_1043 W₁) W₁
      ⟨aux_sym_3055, fun p m => (e p).2 ⟨hW.2.1 (aux_sym_9490 p m).1, (aux_sym_9490 p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := aux_sym_4919 U aux_sym_9003
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (aux_sym_6599.aux_decl_83 ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => aux_sym_1492 (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 aux_sym_1323, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨aux_sym_9003, aux_sym_6212, fun U' a b c => not_le.1 fun z => aux_sym_2799 U' ⟨a, c, aux_sym_2337.trans b.1, z.trans aux_sym_4882⟩ b⟩ hT
    have aux_sym_2934 : N < x := by
      have aux_sym_7933 := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt aux_sym_8367
    obtain ⟨Y', ⟨aux_sym_2778, y2⟩, h_step_28263⟩ := aux_sym_7269 (fun Y' => (F.auxDef_14139 Y (F.aux_sym_4243 θ) Y' ∧ Y' ⊆ AuxNs473 Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨aux_sym_9003, fun p m => ⟨((e p).1 (aux_sym_6212 m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have aux_sym_5144 : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x aux_sym_2934.le a2⟩, aux_sym_2778, fun Z a b =>
      by_contra fun z => h_step_28263 Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have h_step_27514 : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', aux_sym_5144,
      ⟨aux_sym_3055, fun p m => ⟨(aux_sym_9490 p m).1, y2 (aux_sym_2337 m)⟩⟩, fun Z a b => by_contra fun z' => by
        have aux_sym_5336 := (aux_sym_9878 _ aux_sym_3055).2 _ a.1 ⟨b, z'⟩
        have aux_sym_5555 := (aux_sym_9878 _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (aux_sym_9490 p m).2, aux_sym_4648⟩))
    have d1 := (aux_sym_9878 _ aux_sym_9003).2 _ aux_sym_2778.1 ⟨y2, fun z => aux_sym_1492 ((e q).1 (aux_sym_6212 (z (h_step_27514 aux_sym_1323)))).2⟩
    have d2 := aux_sym_7187 aux_sym_3055 hl.1.1 fun p m => hl.1.2 (aux_sym_9490 p m).1
    have d3 := aux_sym_7187 aux_sym_2778.1 hT.1.1 fun p m => (aux_sym_2778.2 m).2
    rw [aux_sym_6635 hT] at aux_sym_4882
    have aux_sym_5663 : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' aux_sym_2778.1 ⟨h_step_27514, z⟩ fun p m => (aux_sym_2778.2 m).1
      rw [aux_sym_6635 hl] at this; omega
    have aux_sym_6133 := aux_sym_9071 _ _ aux_sym_5663
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (aux_sym_2778.2 (h_step_27514 m)).2⟩
    refine aux_sym_6281 N aux_sym_2934 ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (aux_sym_9878 _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have aux_sym_8426 := aux_sym_6599.aux_sym_233 ha
  have aux_sym_6281 := main (R + 1) μ (aux_sym_10407 hR (Le.add (.aux_decl_256 hμ) (Le.add (.aux_decl_256 le_rfl) .aux_sym_373))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have aux_sym_2756 : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.aux_decl_256 hc | exact Le.aux_decl_256 le_rfl | exact Le.mono aux_sym_6869 (by decide) | exact Le.mono h_step_33307 (by decide) | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at aux_sym_6281 aux_sym_2756
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have aux_sym_822 : ∀ W S, _ → _ → AuxStruct232 S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := aux_sym_6281 W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl aux_sym_822
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_2014 (of_mvpoly_subfield_lem_4 h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : AuxNs6792 Y θ Set.univ R (AuxNs473 Y θ 𝒢 a)) N
  have aux_sym_6682 := fun W (h : W ∈ {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 (AuxNs473 Y θ 𝒢 a) W}) => (aux_sym_4919 W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, aux_sym_822 W S h l⟩, h_step_19574 h l⟩ : W ∈ ⋃ T ∈ {S | aux_sym_1043 S ∧ AuxStruct232 S N}, {W | aux_sym_7783 Y θ (AuxNs473 Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset aux_sym_6682, (Set.ncard_le_ncard aux_sym_6682 f1).trans f2, fun W h => ⟨AuxNs6861.mono (aux_sym_2616 W (aux_sym_6682 W h)).2
    (Nat.le_mul_of_pos_left _ u0), (aux_sym_4919 W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (aux_sym_822 W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two aux_sym_8426 _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (aux_sym_10407 c0 (Le.mul (Le.add aux_sym_2756.mono h_step_33307.mono)
    (Le.add (.aux_decl_256 le_rfl) (Le.mul (.aux_decl_256 le_rfl) (Le.mul aux_sym_6869.mono aux_sym_6869.mono))))))

end AuxNs893.A
