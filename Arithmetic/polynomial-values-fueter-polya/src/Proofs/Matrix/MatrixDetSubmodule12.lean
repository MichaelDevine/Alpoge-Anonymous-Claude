module

public import Proofs.Polynomial.PolyMatrixDetMem
public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10033
namespace AuxNs5490
open AuxStruct26.Sub aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (c : AuxNs66 M)

def auxDef_11928 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure AuxNs244 (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (auxDef_11928 c m).1
  fix : ∀ w, (fun _ => w) ∈ (auxDef_11928 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

theorem aux_lem_20990 (m : ℤ) : ∃ π, AuxNs244 c m π := by
  obtain ⟨π, idem, aux_sym_8686, sum, aux_sym_4418, up, -, keep⟩ := c.aux_lem_251
  have aux_sym_6623 : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have h_step_46844 : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (aux_sym_8686 i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (auxDef_11928 c i).1 := fun i w => (aux_sym_4418 i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ linearMapDef_4 (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [h_step_46844 i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [aux_sym_6623]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (aux_sym_4418 m).ge hw
    rw [← congrFun e ()]
    exact aux_sym_6623 m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, h_step_46844 i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, aux_sym_6623, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem aux_eq_lem_14411 (m : ℤ) : c.z.step (m + 1) ⊓ auxDef_11928 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := aux_lem_20990 c m
  exact le_bot_iff.1 fun x hx => aux_sym_334.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem aux_eq_lem_6435 {m : ℤ} (h : m < -c.R) : auxDef_11928 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.aux_sym_3811.2.2.le))

theorem finset_sum_le_lem_139 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ auxDef_11928 c (c.R - i)) : ∑ i ∈ Finset.range N, aux_sym_6360 (Y i) ≤ aux_sym_6360 T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, aux_sym_6360 (Y i) ≤ aux_sym_6360 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using aux_le_lem_9167 _
    | succ n ih =>
      have h₁ := aux_eq_lem_14465 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (aux_eq_lem_14411 c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, aux_eq_zero_lem_1398] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), aux_le_lem_1915 h₃]
  exact (h N le_rfl).trans (aux_le_lem_1915 inf_le_left)

theorem nnreal_le_lem_52 {x : M.F} {R q : ℕ} (hx : AuxNs2652 x R) (hq : q ≠ 0) (m a : ℤ) :
    auxDef_11928 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.aux_lem_27740 (c.aux_sym_3811.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem aux_sym_6670 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    aux_sym_47 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [aux_sym_9294]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem AuxNs244.mem_of_matrix_det_lem_7 {𝔟 : AuxNs4727 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : aux_sym_47 M.W (matrixDef_277 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : AuxNs244 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.auxDef_6872 g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.auxDef_6872 g c) ((aux_eq_lem_6435 c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.aux_decl_164 g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := AuxStruct26.Sub.map _ _) ⟨aux_sym_47 M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (aux_iff_lem_857 _ _).2 fun i' => ?_
      rw [aux_sym_6670]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [aux_sym_9294, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [aux_sym_271, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [aux_sym_271, aux_sym_6670]
  rw [← AuxNs4727.aux_eq_lem_6542 hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := aux_iff_lem_4.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (AuxNs4727.aux_lem_4314 hg 𝔟 c) _ hy.1

theorem finset_sum_eq_lem_128 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem sum_eq_lem_900 (hx : AuxNs2652 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, aux_sym_6360 (x.step (R - i)) = x.aux_sym_181 + (N - R) * M.aux_sym_127 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * aux_sym_6360 (x.step (R - i)) =
      (aux_sym_2804 x ^ 2 + (2 * (N - R) + 1) * x.aux_sym_181 + (N - R) * (N - R + 1) * M.aux_sym_127) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.aux_sym_5814
    have h₂ := hx.aux_sym_9005
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * aux_sym_6360 (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * aux_sym_6360 (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), aux_sym_6360 (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : aux_sym_6360 (x.step (R - N)) = M.aux_sym_127 := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← finset_sum_eq_lem_128] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem finset_sum_le_lem_40 (hx : AuxNs2652 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), aux_sym_6360 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.aux_sym_127 - (n + 1) * aux_sym_1256.aux_decl_680 x a + aux_sym_1256.aux_decl_620 x a := by
  have h := (sum_eq_lem_900 hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * aux_sym_6360 (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (aux_le_lem_9167 _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * aux_sym_6360 (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * aux_sym_6360 (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [finset_sum_eq_lem_128, Nat.cast_choose_two, aux_sym_1256.aux_decl_680, aux_sym_1256.aux_decl_620]
  push_cast at h h₀ ⊢
  linarith

end AuxNs5490
end aux_sym_4249.aux_sym_10033
