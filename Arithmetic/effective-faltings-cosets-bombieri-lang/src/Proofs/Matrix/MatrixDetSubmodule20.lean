module

public import Proofs.Submodule.SubmoduleLinearMapFilter
public import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

namespace AuxStruct177
variable (F : AuxStruct177 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def aux_decl_365 (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def aux_sym_8744 (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.aux_decl_365 f Z n
def aux_sym_5188 (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ aux_sym_241 Z, F.p {k | h k = m} w ∈ aux_sym_241 Z

variable {F}
theorem aux_sym_96.aux_sym_302 {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem aux_sym_96.aux_sym_10834 {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem aux_sym_96.aux_decl_958 {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (Z : M.Sub Unit) : c.aux_decl_958 Unit Z = F.aux_sym_8744 f Z := by
  refine iSup_congr fun n => ?_
  rw [aux_eq_lem_13057, aux_eq_lem_13057, aux_eq_lem_13057, hc.aux_sym_302, hc.aux_sym_10834, ← Int.cast_one, ← Int.cast_add, hc.aux_sym_302]
  rfl
theorem aux_sym_96.eq {c c' : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (hc' : F.aux_sym_96 c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨aux_sym_6440.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), aux_sym_6440.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem aux_lem_27826 (f : I → ℤ) : Monotone (F.aux_sym_8744 f) := by
  obtain ⟨c, hc⟩ := F.aux_exists_lem_489 f
  simpa only [← funext hc.aux_decl_958] using c.aux_mono_lem_64 Unit
theorem aux_eq_lem_15811 (f : I → ℤ) (Z : M.Sub Unit) : val (F.aux_sym_8744 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.aux_exists_lem_489 f
  exact hc.aux_decl_958 Z ▸ c.aux_eq_lem_15836 Unit Z
theorem aux_le_lem_3641 (f : I → ℤ) (Y Z : M.Sub Unit) : AuxStruct315.aux_decl_247 (F.aux_sym_8744 f Y) (F.aux_sym_8744 f Z) ≤ AuxStruct315.aux_decl_247 Y Z :=
  AuxStruct315.aux_le_lem_4863 (F.aux_lem_27826 f) (F.aux_eq_lem_15811 f) Y Z

theorem aux_le_lem_8911 {c c' : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (hc' : F.aux_sym_96 c' g) (hB : ∀ k ∉ B, f k = g k) (X : AuxNs4727 M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : AuxStruct315.aux_decl_247 (X.auxDef_6872 γ c) (X.auxDef_6872 γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, AuxNs55 (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.aux_lem_12286 Bᶜ C
  refine AuxNs4727.aux_le_lem_8911 hγ X c c' (F.aux_lem_16586 B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← aux_eq_lem_12482]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem aux_le_lem_8769 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 f Z) (F.aux_sym_8744 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.aux_exists_lem_489 f
  obtain ⟨c', hc'⟩ := F.aux_exists_lem_489 g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [AuxNs4727.aux_lem_15493 one, hc.aux_decl_958, hc'.aux_decl_958] using F.aux_le_lem_8911 hc hc' hB (AuxNs4727.const Z) one

variable {F}
theorem aux_lem_11306 {n : ℤ} {y : M.W} :
    y ∈ aux_sym_241 (F.aux_decl_365 f Z n) ↔ ∃ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, aux_sym_6589, e⟩ := aux_iff_lem_143.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.aux_iff_lem_468.1 hy'
    rw [← h₁, ← e, map_add, aux_eq_zero_lem_915 aux_sym_6589 (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact aux_eq_lem_11623 hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨aux_iff_lem_143.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (aux_mem_lem_596 hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, aux_mem_lem_596 hz' fun k _ h => le_of_eq h⟩
    have := F.aux_eq_lem_7469 Set.univ {k | f k = n} z
    rw [Set.univ_inter, aux_eq_lem_8544] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem aux_lem_12392 {n : ℤ} {z : M.W} (hz : z ∈ aux_sym_241 Z) (hz' : z ∈ aux_sym_241 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ aux_sym_241 (F.aux_sym_8744 f Z) := aux_lem_11169 (le_iSup (F.aux_decl_365 f Z) n) (aux_lem_11306.2 ⟨z, hz, hz', rfl⟩)
theorem eq_of_finset_lem_174 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.aux_sym_8744 f Z = s.sup (F.aux_decl_365 f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.aux_decl_365 f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine aux_le_lem_9455 fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := aux_lem_11306.1 hy
    rw [aux_eq_zero_lem_915 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem le_of_submodule_lem_10 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : aux_sym_241 (F.aux_sym_8744 f Z) ≤ T := by
  rw [eq_of_finset_lem_174 (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine le_of_submodule_finset_lem_2 fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := aux_lem_11306.1 hy
  exact H n z hz hz'
theorem aux_sym_963 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ aux_sym_241 T) : F.aux_sym_8744 f Z ≤ T :=
  aux_le_lem_9455 fun _ hw => le_of_submodule_lem_10 H hw
theorem aux_le_lem_7439 {T : M.Sub Unit} (aux_sym_5944 : F.aux_sym_5188 h Z) (H : ∀ k₀, ∀ z ∈ aux_sym_241 Z,
    z ∈ aux_sym_241 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ aux_sym_241 T) : F.aux_sym_8744 f Z ≤ T := by
  refine aux_sym_963 fun n z hz hz' => ?_
  rw [← F.finset_sum_eq_lem_147 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← aux_eq_lem_9013]
    exact H k₀ _ (aux_sym_5944 _ z hz) (aux_mem_lem_596 hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [aux_eq_zero_lem_915 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem aux_lem_10730 (F : AuxStruct177 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.aux_sym_5188 f (F.aux_sym_8744 (-f) Z) := by
  intro m w hw
  refine le_of_submodule_lem_10 (T := (aux_sym_241 (F.aux_sym_8744 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [aux_eq_lem_16113 (F.aux_sym_8811 _ z) (B := {k | f k = m}) (by tiles)]
    exact aux_lem_12392 hz hz'
  · rw [aux_eq_zero_lem_915 (F.aux_sym_8811 _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem aux_eq_lem_5157 (F : AuxStruct177 M I) (f : I → ℤ) (A : Set I) : F.aux_sym_8744 f (F.E A) = F.E A :=
  AuxStruct315.aux_eq_lem_1841 (aux_sym_963 fun _ _ hz _ => aux_mem_lem_596 hz fun _ hk _ => hk) (F.aux_eq_lem_15811 f _).ge
theorem aux_le_lem_8181 (F : AuxStruct177 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.aux_sym_8744 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.aux_eq_lem_15811 f (Z ⊓ _)]
  congr 1
  refine le_antisymm (aux_le_lem_9455 fun w hw => ?_)
    (le_inf (F.aux_lem_27826 f inf_le_left) ((F.aux_lem_27826 f inf_le_right).trans (F.aux_eq_lem_5157 f _).le))
  rw [← F.aux_iff_lem_468.1 hw.2]
  refine le_of_submodule_lem_10 (T := (aux_sym_241 (F.aux_sym_8744 f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [aux_eq_lem_16113 (F.aux_sym_8811 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact aux_lem_12392 ⟨hz, aux_lem_11169 (aux_le_lem_7464 fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [aux_eq_zero_lem_915 (F.aux_sym_8811 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem aux_eq_lem_13990 (aux_sym_5944 : F.aux_sym_5188 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.aux_sym_8744 f Z = F.aux_sym_8744 g Z := by
  refine AuxStruct315.aux_eq_lem_1841 (aux_le_lem_7439 aux_sym_5944 fun k₀ z hz hz' => ?_) (by rw [aux_eq_lem_15811, aux_eq_lem_15811])
  rw [aux_eq_lem_11623 hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact aux_lem_12392 hz (aux_lem_11169 (aux_le_lem_7464 fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem aux_lem_21118 (hY : F.aux_sym_5188 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.aux_sym_8744 g (F.aux_sym_8744 f Y) = F.aux_sym_8744 g Y := by
  refine (AuxStruct315.aux_eq_lem_1841 (aux_le_lem_7439 hY fun k₀ z hz hz' => ?_) (by rw [aux_eq_lem_15811, aux_eq_lem_15811, aux_eq_lem_15811])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ aux_sym_241 (F.aux_sym_8744 f Y) :=
    aux_lem_12392 hz (aux_lem_11169 (aux_le_lem_7464 fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := aux_lem_12392 (f := g) (n := g k₀) h₁ (aux_mem_lem_596 hz' fun k hk _ => hk.1)
  rwa [aux_eq_lem_9013, aux_eq_lem_11623 hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem aux_le_lem_5936 (hY : F.aux_sym_5188 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 g (F.aux_sym_8744 f Y)) (F.aux_sym_8744 g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← aux_lem_21118 hY ref]
  refine (F.aux_le_lem_3641 g _ _).trans (F.aux_le_lem_8769 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end AuxStruct177

def aux_sym_5571 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem aux_le_lem_2218 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : aux_sym_5571 x s Z ≤ s.card * M.aux_sym_127 := by
  rw [aux_sym_5571]
  simpa using Finset.sum_le_card_nsmul s _ M.aux_sym_127 fun n _ => AuxStruct315.aux_sym_5520 (le_top (a := Z ⊓ x n))
theorem card_le_of_finset_lem_78 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    aux_sym_5571 x s Y - aux_sym_5571 x s Z ≤ s.card * AuxStruct315.aux_decl_247 Y Z := by
  rw [aux_sym_5571, aux_sym_5571, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (AuxStruct315.aux_decl_247 Y Z) fun n _ =>
    ((le_abs_self _).trans (AuxStruct315.aux_le_lem_3476 _ _)).trans (AuxStruct315.aux_le_lem_9678 Y Z (x n))

namespace AuxStruct177
variable (F : AuxStruct177 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem aux_le_lem_6296 (A : Set I) : F.aux_sym_8744 g (Z ⊓ F.E A) ≤ F.aux_sym_8744 g Z ⊓ F.E A :=
  le_inf (F.aux_lem_27826 g inf_le_left) ((F.aux_lem_27826 g inf_le_right).trans (F.aux_eq_lem_5157 g A).le)
theorem aux_le_lem_4954 (A : ℤ → Set I) : aux_sym_5571 (fun n => F.E (A n)) s Z ≤ aux_sym_5571 (fun n => F.E (A n)) s (F.aux_sym_8744 g Z) :=
  Finset.sum_le_sum fun n _ => (F.aux_eq_lem_15811 g _).ge.trans (AuxStruct315.aux_sym_5520 (F.aux_le_lem_6296 g Z (A n)))
theorem aux_le_lem_147 : aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s (F.aux_sym_8744 f Z) = aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.aux_le_lem_8181 f Z n
theorem aux_le_lem_1781 (n : ℤ) : (F.aux_sym_8744 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.aux_sym_8744 g (F.aux_decl_365 f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.aux_lem_16586 {k | n < f k}
  have hU : F.aux_sym_8744 g (S ⊓ Q) ≤ Q := (F.aux_le_lem_6296 g S _).trans inf_le_right
  have h_step_32314 : P ≤ F.aux_sym_8744 g S := (F.aux_eq_lem_5157 g _).ge.trans (F.aux_lem_27826 g le_sup_right)
  have aux_sym_4268 : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := AuxStruct315.aux_sym_4634 U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, aux_sym_7861.val_bot, add_zero] at this
  have e : F.aux_sym_8744 g (S ⊓ Q) ⊔ P = F.aux_sym_8744 g S := by
    refine AuxStruct315.aux_eq_lem_1841 (sup_le (F.aux_lem_27826 g inf_le_left) h_step_32314) (le_of_eq ?_)
    rw [aux_sym_4268 _ hU, aux_eq_lem_15811, aux_eq_lem_15811, ← aux_sym_4268 _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.aux_sym_8744 g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.aux_lem_27826 g le_sup_left) h_step_32314)
    _ = F.aux_sym_8744 g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem aux_le_lem_9592 (hs : ∀ k, f k ∈ s) : AuxStruct315.aux_decl_247 (F.aux_sym_8744 f (F.aux_sym_8744 g Z)) (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) ≤
    2 * (aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s (F.aux_sym_8744 g Z) - aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have aux_sym_6589 : val (F.aux_sym_8744 f (F.aux_sym_8744 g Z)) = val (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) := by simp only [aux_eq_lem_15811]
  have h₁ := AuxStruct315.aux_eq_lem_9494 (F.aux_sym_8744 f (F.aux_sym_8744 g Z)) (F.aux_sym_8744 g (F.aux_sym_8744 f Z))
  rw [AuxStruct315.aux_eq_lem_3486, show AuxStruct315.rel (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) _ = AuxStruct315.rel _ (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [eq_of_finset_lem_174 (f := f) (Z := F.aux_sym_8744 g Z) hs, aux_sym_5571, aux_sym_5571, ← Finset.sum_sub_distrib]
  refine (AuxStruct315.sum_le_of_finset_lem_69 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (AuxStruct315.aux_le_lem_9646 _ ((F.aux_le_lem_1781 f g Z n).trans (F.aux_lem_27826 g (le_iSup (F.aux_decl_365 f Z) n)))).trans ?_
  refine ((AuxStruct315.aux_le_lem_8682 _ _ _).trans (AuxStruct315.aux_le_lem_7067 _ _ _)).trans (le_of_eq ?_)
  rw [AuxStruct315.rel, inf_eq_right.2 (F.aux_le_lem_6296 g Z _), aux_eq_lem_15811]
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
