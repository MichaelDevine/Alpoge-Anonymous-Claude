module

public import Proofs.Submodule.SubmoduleLinearMapFilter2
public import Proofs.Measure.MeasureIntegrableIntegralLe42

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
  rw [(hc n).1]; congr 1; ext; simp
theorem aux_sym_96.aux_sym_10834 {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem aux_sym_96.aux_decl_958 {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (Z : M.Sub Unit) :
    c.aux_decl_958 Unit Z = F.aux_sym_8744 f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [aux_eq_lem_13057, aux_decl_365, e, hc.aux_sym_302, hc.aux_sym_10834]
theorem aux_sym_96.eq {c c' : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (hc' : F.aux_sym_96 c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨aux_sym_6440.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    aux_sym_6440.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem aux_lem_27826 (f : I → ℤ) : Monotone (F.aux_sym_8744 f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem aux_eq_lem_15811 (f : I → ℤ) (Z : M.Sub Unit) : val (F.aux_sym_8744 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.aux_exists_lem_489 f
  rw [← hc.aux_decl_958]; exact c.aux_eq_lem_15836 Unit Z
theorem aux_le_lem_3641 (f : I → ℤ) (Y Z : M.Sub Unit) : AuxStruct315.aux_decl_247 (F.aux_sym_8744 f Y) (F.aux_sym_8744 f Z) ≤ AuxStruct315.aux_decl_247 Y Z :=
  AuxStruct315.aux_le_lem_4863 (F.aux_lem_27826 f) (F.aux_eq_lem_15811 f) Y Z
theorem aux_le_lem_8911 {c c' : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c f) (hc' : F.aux_sym_96 c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : AuxNs4727 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    AuxStruct315.aux_decl_247 (X.auxDef_6872 γ c) (X.auxDef_6872 γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← aux_eq_lem_12482, ← aux_eq_lem_12482]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := AuxNs4727.aux_le_lem_8911 hγ X c c' (F.aux_lem_16586 Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, aux_lem_12286, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem aux_le_lem_8769 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 f Z) (F.aux_sym_8744 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.aux_exists_lem_489 f; obtain ⟨c', hc'⟩ := F.aux_exists_lem_489 g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.aux_le_lem_8911 hc hc' hB (AuxNs4727.const Z) h1
  rwa [AuxNs4727.aux_lem_15493 h1, AuxNs4727.aux_lem_15493 h1, hc.aux_decl_958, hc'.aux_decl_958] at this
variable {F}
theorem aux_lem_11306 {n : ℤ} {y : M.W} :
    y ∈ aux_sym_241 (F.aux_decl_365 f Z n) ↔ ∃ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_iff_lem_143.1 (aux_iff_lem_830.1 hy).1
    refine ⟨u, (aux_iff_lem_830.1 hu).1, (aux_iff_lem_830.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← aux_eq_zero_lem_915 aux_sym_6589 (B := {k | f k = n}) (by tiles), ← map_add,
      aux_eq_lem_11623 (aux_iff_lem_830.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.aux_iff_lem_468.1 (aux_iff_lem_830.1 hu).2,
      F.aux_iff_lem_468.1 (aux_lem_11169 (aux_le_lem_7464 (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) aux_sym_6589)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine aux_iff_lem_830.2 ⟨aux_iff_lem_143.2 ⟨z, aux_iff_lem_830.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (aux_mem_lem_596 hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      aux_mem_lem_596 hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.aux_iff_lem_468.1 hz']
    rw [← F.aux_eq_lem_7469 _ {k | f k = n}, add_neg_cancel_right,
      aux_eq_lem_11623 hz' (B' := {k | f k = n}) (by tiles)]
theorem aux_lem_12392 {n : ℤ} {z : M.W} (hz : z ∈ aux_sym_241 Z) (hz' : z ∈ aux_sym_241 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ aux_sym_241 (F.aux_sym_8744 f Z) :=
  aux_lem_11169 (le_iSup (F.aux_decl_365 f Z) n) (aux_lem_11306.2 ⟨z, hz, hz', rfl⟩)
theorem eq_of_finset_lem_174 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.aux_sym_8744 f Z = s.sup (F.aux_decl_365 f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.aux_decl_365 f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine aux_le_lem_9455 fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := aux_lem_11306.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), aux_eq_zero_lem_1987]; exact zero_mem _
theorem le_of_submodule_lem_10 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    aux_sym_241 (F.aux_sym_8744 f Z) ≤ T := by
  rw [eq_of_finset_lem_174 (s := Finset.univ.image f) (by simp)]
  exact le_of_submodule_finset_lem_2 fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := aux_lem_11306.1 hy; exact H n z hz hz'
theorem aux_sym_963 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ aux_sym_241 Z, z ∈ aux_sym_241 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ aux_sym_241 T) : F.aux_sym_8744 f Z ≤ T :=
  aux_le_lem_9455 fun _ hw => le_of_submodule_lem_10 H hw
theorem aux_le_lem_7439 {T : M.Sub Unit} (aux_sym_5944 : F.aux_sym_5188 h Z) (H : ∀ k₀, ∀ z ∈ aux_sym_241 Z,
    z ∈ aux_sym_241 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ aux_sym_241 T) : F.aux_sym_8744 f Z ≤ T := by
  refine aux_sym_963 fun n z hz hz' => ?_
  rw [← F.finset_sum_eq_lem_147 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.aux_eq_lem_9013]
    exact H k₀ _ (aux_sym_5944 _ z hz) (aux_mem_lem_596 hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      aux_eq_zero_lem_1987]; exact zero_mem _
theorem aux_lem_10730 (F : AuxStruct177 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.aux_sym_5188 f (F.aux_sym_8744 (-f) Z) :=
    fun m _ hw =>
  le_of_submodule_lem_10 (T := (aux_sym_241 (F.aux_sym_8744 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.aux_eq_lem_9013]
    by_cases e : m = -n
    · rw [aux_eq_lem_11623 hz' (B' := {k | (-f) k = n}) (by tiles)]; exact aux_lem_12392 hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), aux_eq_zero_lem_1987]
      exact zero_mem _) hw
theorem aux_eq_lem_5157 (F : AuxStruct177 M I) (f : I → ℤ) (A : Set I) : F.aux_sym_8744 f (F.E A) = F.E A :=
  AuxStruct315.aux_eq_lem_1841 (aux_sym_963 fun _ _ hz _ => aux_mem_lem_596 hz fun _ hk _ => hk) (F.aux_eq_lem_15811 f _).ge
theorem aux_le_lem_8181 (F : AuxStruct177 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.aux_sym_8744 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.aux_eq_lem_15811 f (Z ⊓ _)]
  refine congrArg val (le_antisymm (aux_le_lem_9455 fun w hw => ?_)
    (le_inf (F.aux_lem_27826 f inf_le_left) ((F.aux_lem_27826 f inf_le_right).trans (F.aux_eq_lem_5157 f _).le)))
  have := le_of_submodule_lem_10 (T := (aux_sym_241 (F.aux_sym_8744 f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (aux_iff_lem_830.1 hw).1
  · rwa [Submodule.mem_comap, F.aux_iff_lem_468.1 (aux_iff_lem_830.1 hw).2] at this
  rw [Submodule.mem_comap, F.aux_eq_lem_9013]
  by_cases hl : n ≤ l
  · rw [aux_eq_lem_11623 hz' (B' := {k | f k = l}) (by tiles)]
    exact aux_lem_12392 (aux_iff_lem_830.2 ⟨hz, aux_lem_11169 (aux_le_lem_7464 fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [aux_eq_zero_lem_915 hz' (by tiles)]; exact zero_mem _
theorem aux_eq_lem_13990 (aux_sym_5944 : F.aux_sym_5188 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.aux_sym_8744 f Z = F.aux_sym_8744 g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.aux_sym_8744 f Z ≤ F.aux_sym_8744 g Z :=
    fun {f g} H => aux_le_lem_7439 aux_sym_5944 fun k₀ z hz hz' => by
      rw [aux_eq_lem_11623 hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact aux_lem_12392 hz (aux_lem_11169 (aux_le_lem_7464 fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem aux_lem_21118 (hY : F.aux_sym_5188 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.aux_sym_8744 g (F.aux_sym_8744 f Y) = F.aux_sym_8744 g Y := by
  refine (AuxStruct315.aux_eq_lem_1841 (aux_le_lem_7439 hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [aux_eq_lem_15811, aux_eq_lem_15811, aux_eq_lem_15811]))).symm
  have hw := aux_lem_12392 (f := f) hz
    (aux_lem_11169 (aux_le_lem_7464 fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := aux_lem_12392 (f := g) hw (aux_mem_lem_596 hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.aux_eq_lem_9013, aux_eq_lem_11623 hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem aux_le_lem_5936 (hY : F.aux_sym_5188 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    AuxStruct315.aux_decl_247 (F.aux_sym_8744 g (F.aux_sym_8744 f Y)) (F.aux_sym_8744 g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have aux_sym_3679 : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← aux_lem_21118 (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.aux_le_lem_3641 g _ _).trans (F.aux_le_lem_8769 aux_sym_3679 Y)
end AuxStruct177
def aux_sym_5571 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem aux_le_lem_2218 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    aux_sym_5571 x s Z ≤ s.card * M.aux_sym_127 :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => aux_sym_7861.aux_sym_630 (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem card_le_of_finset_lem_78 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    aux_sym_5571 x s Y - aux_sym_5571 x s Z ≤ s.card * AuxStruct315.aux_decl_247 Y Z := by
  rw [aux_sym_5571, aux_sym_5571, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((AuxStruct315.aux_le_lem_3476 _ _).trans (AuxStruct315.aux_le_lem_9678 Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace AuxStruct177
variable (F : AuxStruct177 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem aux_le_lem_6296 (A : Set I) : F.aux_sym_8744 g (Z ⊓ F.E A) ≤ F.aux_sym_8744 g Z ⊓ F.E A :=
  le_inf (F.aux_lem_27826 g inf_le_left) ((F.aux_lem_27826 g inf_le_right).trans (F.aux_eq_lem_5157 g A).le)
theorem aux_le_lem_4954 (A : ℤ → Set I) :
    aux_sym_5571 (fun n => F.E (A n)) s Z ≤ aux_sym_5571 (fun n => F.E (A n)) s (F.aux_sym_8744 g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.aux_eq_lem_15811 g _).symm.le.trans (AuxStruct315.aux_sym_5520 (F.aux_le_lem_6296 g Z (A n)))
theorem aux_le_lem_147 :
    aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s (F.aux_sym_8744 f Z) = aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.aux_le_lem_8181 f Z n
theorem aux_le_lem_1781 (n : ℤ) :
    (F.aux_sym_8744 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.aux_sym_8744 g (F.aux_decl_365 f Z n) := by
  refine aux_le_lem_9455 fun w hw => ?_
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_iff_lem_143.1 (aux_iff_lem_830.1 hw).1
  rw [← F.aux_iff_lem_468.1 (aux_iff_lem_830.1 hw).2, map_add, aux_eq_zero_lem_915 aux_sym_6589 (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (le_of_submodule_lem_10 (T := (aux_sym_241 (F.aux_sym_8744 g (F.aux_decl_365 f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.aux_eq_lem_9013, Set.inter_comm, ← F.aux_eq_lem_9013]
  exact aux_lem_12392 (aux_lem_11306.2 ⟨z, (aux_iff_lem_830.1 hz).1, (aux_iff_lem_830.1 hz).2,
    (aux_eq_lem_11623 (aux_iff_lem_830.1 hz).2 (by tiles)).symm⟩) (aux_mem_lem_596 hz' fun _ hk _ => hk)
theorem aux_le_lem_9592 (hs : ∀ k, f k ∈ s) : AuxStruct315.aux_decl_247 (F.aux_sym_8744 f (F.aux_sym_8744 g Z)) (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) ≤
    2 * (aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s (F.aux_sym_8744 g Z) -
      aux_sym_5571 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, AuxStruct315.rel (t.sup (F.aux_decl_365 f (F.aux_sym_8744 g Z))) (F.aux_sym_8744 g (F.aux_sym_8744 f Z)) ≤
      ∑ n ∈ t, (val (F.aux_sym_8744 g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (AuxStruct315.aux_sym_7315 bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (AuxStruct315.aux_le_lem_717 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.aux_le_lem_1781 f g Z n).trans (F.aux_lem_27826 g (le_iSup (F.aux_decl_365 f Z) n))
    refine (AuxStruct315.aux_le_lem_9646 _ hX).trans ((AuxStruct315.aux_le_lem_8682 _ _ _).trans
      ((AuxStruct315.aux_le_lem_7067 _ _ _).trans_eq ?_))
    rw [AuxStruct315.rel, inf_eq_right.2 (F.aux_le_lem_6296 g Z _), F.aux_eq_lem_15811]
  have h1 := sub s
  rw [← eq_of_finset_lem_174 (F := F) (Z := F.aux_sym_8744 g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := AuxStruct315.aux_eq_lem_9494 (F.aux_sym_8744 f (F.aux_sym_8744 g Z)) (F.aux_sym_8744 g (F.aux_sym_8744 f Z))
  simp only [aux_eq_lem_15811, sub_self] at h2
  simp only [aux_sym_5571, AuxStruct315.aux_eq_lem_3486]
  linarith
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
