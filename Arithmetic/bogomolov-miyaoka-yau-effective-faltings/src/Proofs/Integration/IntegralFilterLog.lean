module

public import Proofs.Convex.ConvexMeasureIntegralDefs
import Proofs.Finset.FinsetIff
import Proofs.Finset.ExpLogFinset3
import Proofs.Finset.FinsetSumProdEq2
import Proofs.Measure.MeasureIntegrableIntegralEq12

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

abbrev aux_decl_75 (I : Finset auxDef_9505) : Type := (n : I) → Fin (AuxClass.size (n : auxDef_9505))

def aux_sym_8238 (I : Finset auxDef_9505) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → aux_decl_75 I // ∀ a, #{i | ω i = a} * Fintype.card (aux_decl_75 I) = 2 ^ j}

instance (I : Finset auxDef_9505) (j : ℕ) : Fintype (aux_sym_8238 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset auxDef_9505) (j : ℕ) : DecidableEq (aux_sym_8238 I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev AuxNs1832 (I : Finset auxDef_9505) (j : ℕ) : Type := Fin (2 ^ j) → Finset (aux_decl_75 I)

variable {I J : Finset auxDef_9505} {j : ℕ}

open Classical in
def aux_sym_205 (Y : aux_sym_384 auxDef_9505) (a : aux_decl_75 I) : Finset (aux_decl_75 I) := univ.filter fun b => Y (aux_sym_383 I a) (aux_sym_383 I b)

def aux_sym_8238.aux_sym_5829 (Y : aux_sym_384 auxDef_9505) (ω : aux_sym_8238 I j) : AuxNs1832 I j := fun i => aux_sym_205 Y (ω.1 i)

def aux_sym_9555 (Y : aux_sym_384 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : ℝ :=
  Real.log #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j))

def aux_sym_2064 (I : Finset auxDef_9505) (j : ℕ) : ℝ := Real.log (Fintype.card (aux_sym_8238 I j))

def aux_sym_197 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def integralFinsetDef_2 (x : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : ℝ := aux_sym_197 j / 2 * ∫ t in Set.Ioi (0 : ℝ), aux_sym_9555 (x t) I j

def AuxNs6574 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem aux_sym_8238.aux_lem_590 (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) (a : aux_decl_75 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (aux_decl_75 I) = 2 ^ j := AuxNs4541.AuxNs1110.aux_lem_22176 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (aux_sym_8238 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.aux_lem_590 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem aux_sym_8238.aux_eq_lem_7601 (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem aux_sym_8238.aux_eq_lem_13712 (Y : aux_sym_384 auxDef_9505) (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) :
    (g • ω).aux_sym_5829 Y = fun i => ω.aux_sym_5829 Y (g⁻¹ i) := rfl

theorem aux_sym_8238.aux_lem_20832 (h : I ⊆ J) (ω : aux_sym_8238 J j) (a : aux_decl_75 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (aux_decl_75 I) = 2 ^ j :=
  AuxNs4541.AuxNs1110.map ω.2 (AuxNs4541.card_of_finset_lem_12 h fun n : auxDef_9505 => Fin (AuxClass.size n)) a

def aux_sym_8238.aux_sym_81 (h : I ⊆ J) (ω : aux_sym_8238 J j) : aux_sym_8238 I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.aux_lem_20832 h⟩

private theorem card_eq_lem_11 : Fintype.card (aux_decl_75 I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_eq_lem_55 (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (aux_decl_75 I) := by
  rw [Fintype.card_fin, card_eq_lem_11, ← pow_add, Nat.sub_add_cancel h]

private theorem aux_eq_lem_107 (a : aux_decl_75 I) (n : I) : aux_sym_383 I a n = a n := dite_eq_left n.2

private theorem aux_injective_lem_8 : Function.Injective (aux_sym_383 I : aux_decl_75 I → auxDef_77 auxDef_9505) := fun a b e =>
  funext fun n => by rw [← aux_eq_lem_107 a, e, aux_eq_lem_107]

private theorem aux_iff_lem_71 {Y : aux_sym_384 auxDef_9505} {a b : aux_decl_75 I} : aux_sym_205 Y a = aux_sym_205 Y b ↔ Y (aux_sym_383 I a) (aux_sym_383 I b) := by
  simp only [aux_sym_205, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem aux_sym_8238.aux_iff_lem_904 {Y : aux_sym_384 auxDef_9505} {ω ω' : aux_sym_8238 I j} :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ ∀ i, Y (aux_sym_383 I (ω.1 i)) (aux_sym_383 I (ω'.1 i)) := by
  simp only [funext_iff, aux_sym_8238.aux_sym_5829, aux_iff_lem_71]

theorem aux_sym_8238.aux_nonempty_lem (h : #I ≤ j) : Nonempty (aux_sym_8238 I j) := by
  obtain ⟨ω, hω⟩ := AuxNs4541.card_exists_lem (card_eq_lem_55 h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (aux_sym_8238 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := AuxNs4541.AuxNs1110.aux_lem_25296 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem aux_exists_lem_337 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs392) : ∃ E, AuxNs6574 x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : aux_sym_384 auxDef_9505) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra aux_sym_8036
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have aux_sym_1520 : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => aux_sym_8036 <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, aux_sym_1520⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ aux_sym_1520
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem AuxNs6574.mono {x : aux_sym_1917 auxDef_9505} {E E' : Finset ℝ} (h : AuxNs6574 x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    AuxNs6574 x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem aux_sym_8238.aux_injective_lem_363 : Function.Injective (aux_sym_8238.aux_sym_5829 ⊥ : aux_sym_8238 I j → AuxNs1832 I j) :=
  fun _ _ e => Subtype.ext (funext fun i => aux_injective_lem_8 (aux_sym_8238.aux_iff_lem_904.1 e i))

theorem aux_sym_8238.aux_eq_lem_10574 {Y Y' : aux_sym_384 auxDef_9505} (h : Y ≤ Y') {ω ω' : aux_sym_8238 I j} (e : ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y) :
    ω.aux_sym_5829 Y' = ω'.aux_sym_5829 Y' :=
  aux_sym_8238.aux_iff_lem_904.2 fun i => h (aux_sym_8238.aux_iff_lem_904.1 e i)

theorem aux_sym_8238.aux_iff_lem_678 (h : I ⊆ J) {Y : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (ω ω' : aux_sym_8238 J j) :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ (ω.aux_sym_81 h).aux_sym_5829 Y = (ω'.aux_sym_81 h).aux_sym_5829 Y := by
  have hres (η : aux_sym_8238 J j) (i) : Y (aux_sym_383 J (η.1 i)) (aux_sym_383 I ((η.aux_sym_81 h).1 i)) :=
    hY (AuxNs2836.aux_iff_lem_2007.2 fun n hn => (aux_eq_lem_107 _ ⟨n, h hn⟩).trans (aux_eq_lem_107 ((η.aux_sym_81 h).1 i) ⟨n, hn⟩).symm)
  simp only [aux_sym_8238.aux_iff_lem_904]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem aux_eq_zero_lem_1922 : aux_sym_9555 ⊤ I j = 0 := by
  have h : #(univ.image (aux_sym_8238.aux_sym_5829 ⊤ : aux_sym_8238 I j → AuxNs1832 I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact aux_sym_8238.aux_iff_lem_904.2 fun _ => trivial
  rw [aux_sym_9555]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem le_of_finset_lem_125 (I : Finset auxDef_9505) : ∃ C : ℝ, ∀ (Y : aux_sym_384 auxDef_9505) (j : ℕ), #I ≤ j →
    |aux_sym_9555 Y I j - 2 ^ j * aux_sym_6188 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (aux_decl_75 I), fun Y j hj => ?_⟩
  have h := AuxNs4541.log_card_le_lem_129 (by positivity) (card_eq_lem_55 hj) (aux_sym_205 Y : aux_decl_75 I → Finset (aux_decl_75 I))
  have aux_sym_9320 : (AuxNs4541.aux_sym_4681 (Fin (2 ^ j)) (aux_decl_75 I) (2 ^ j)).image (aux_sym_205 Y ∘ ·) =
      univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j) := by
    ext z
    simp only [mem_image, AuxNs4541.aux_iff_lem_875, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have h_step_22216 (a : aux_decl_75 I) : ({b | aux_sym_205 Y b = aux_sym_205 Y a} : Finset (aux_decl_75 I)) = aux_sym_205 Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, aux_iff_lem_71]
    simp only [aux_sym_205, mem_filter, mem_univ, true_and]
  have aux_sym_5417 : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, aux_sym_9320] at h
  simp only [h_step_22216, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem sum_of_finset_lem_2 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs392) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : AuxNs6574 x (univ.image fun α : Fin n => e α.succ)) (I : Finset auxDef_9505) (j : ℕ) :
    integralFinsetDef_2 x I j = aux_sym_197 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * aux_sym_9555 (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have aux_sym_5024 (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [integralFinsetDef_2, ← h0, (AuxNs4541.integrable_integral_eq_lem e he.monotone (fun α => aux_sym_9555 (x (e α.succ)) I j)
    (fun α t ht => by rw [aux_sym_5024 α t ht]) fun t ht => by rw [htop t ht, aux_eq_zero_lem_1922]).2]

theorem aux_lem_30523 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → aux_sym_384 auxDef_9505) (hY : Monotone Y) (h0 : Y 0 ≤ aux_sym_3124 I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : aux_sym_8238 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = aux_sym_9555 (Y i.castSucc) I j - aux_sym_9555 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.aux_sym_5829 (Y m) = ω'.aux_sym_5829 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := aux_sym_8238.aux_nonempty_lem hj
  have hinv (m) : AuxNs4541.AuxNs123 (Equiv.Perm (Fin (2 ^ j))) (aux_sym_8238.aux_sym_5829 (Y m) : aux_sym_8238 I j → AuxNs1832 I j) :=
    fun g ω ω' => by
      simp only [aux_sym_8238.aux_iff_lem_904, aux_sym_8238.aux_eq_lem_7601]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (aux_sym_8238.aux_sym_5829 (Y 0) : aux_sym_8238 I j → AuxNs1832 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (aux_eq_lem_107 _ n).symm.trans <|
      (AuxNs2836.aux_iff_lem_2007.1 (h0 (aux_sym_8238.aux_iff_lem_904.1 e i)) n n.2).trans (aux_eq_lem_107 _ n)
  obtain ⟨n, e, hn, he⟩ := AuxNs4541.aux_lem_30523 (fun m => (aux_sym_8238.aux_sym_5829 (Y m) : aux_sym_8238 I j → AuxNs1832 I j)) hinv
    (fun i _ _ => aux_sym_8238.aux_eq_lem_10574 (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => aux_sym_8238.aux_iff_lem_904.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (aux_sym_8238.aux_sym_5829 (Y m) : aux_sym_8238 I j → AuxNs1832 I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have aux_sym_1930 : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [aux_sym_9555, aux_sym_9555, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 aux_sym_1930) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem aux_eq_lem_2800 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (aux_decl_75 I), ∀ a, aux_sym_383 I (τ a) = g (aux_sym_383 I a) := by
  let f (a : aux_decl_75 I) : aux_decl_75 I := fun n => g (aux_sym_383 I a) n
  have hf (a) : aux_sym_383 I (f a) = g (aux_sym_383 I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact aux_eq_lem_107 (f a) ⟨n, hn⟩
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 _) n hn, aux_sym_383, aux_sym_383, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => aux_injective_lem_8 (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem aux_lem_1187 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : aux_sym_8238 I j ≃ aux_sym_8238 I j, ∀ (Y : aux_sym_384 auxDef_9505) ω ω',
      (e ω).aux_sym_5829 (Y.move g) = (e ω').aux_sym_5829 (Y.move g) ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  obtain ⟨τ, hτ⟩ := aux_eq_lem_2800 hg
  let act (σ : Equiv.Perm (aux_decl_75 I)) (ω : aux_sym_8238 I j) : aux_sym_8238 I j := ⟨fun i => σ (ω.1 i), AuxNs4541.AuxNs1110.aux_lem_29923 ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [aux_sym_8238.aux_iff_lem_904, aux_sym_8238.aux_iff_lem_904]
  refine forall_congr' fun i => ?_
  change (Y.move g) (aux_sym_383 I (τ (ω.1 i))) (aux_sym_383 I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, AuxNs2836.aux_iff_lem_1832, g.symm_apply_apply, g.symm_apply_apply]

theorem aux_lem_29551 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  AuxNs2836.aux_lem_29551 hg h

end aux_sym_4249.AuxNs65
