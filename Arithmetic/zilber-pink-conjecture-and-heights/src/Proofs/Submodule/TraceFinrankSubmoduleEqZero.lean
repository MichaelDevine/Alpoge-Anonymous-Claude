import Proofs.Submodule.SubmoduleLinearMapExpLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G}
  {y E w x z : G} {p : ∀ r, (Fin r → G) → Prop}

theorem AuxStruct67.aux_sym_3011 (C : AuxStruct67 κ θ) {a b : ℝ} (h : ⁅w, x⁆ = a • x) (k : ⁅w, z⁆ = b • z) (n : a + b ≠ 0) : κ x z = 0 := by
  have := C.aux_decl_130 w x z
  simp only [h, k, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith : (a + b) * κ x z = 0)).resolve_left n

theorem aux_sym_6424.top (F : aux_sym_6424 W) (n : x ≠ 0) : ∃ b, x ∈ W b ∧ ∀ c, x ∈ W c → c ≤ b :=
  let ⟨B, h1, h2⟩ := F.aux_sym_1207
  Int.exists_greatest_of_bdd (P := fun b => x ∈ W b) ⟨B, fun _ hb => le_of_not_ge fun k => n (h1.le (F.anti k hb))⟩
    ⟨-B, h2.ge trivial⟩

def submoduleISupDef_2 (w : G) (m : ℤ) : Submodule ℝ G := ⨆ ν : ℝ, ⨆ _ : (m : ℝ) ≤ ν, ev w ν
def AuxNs1221 (w : G) : Prop := ∀ (c : ℝ) (x : G), x ≠ 0 → ⁅w, x⁆ = c • x → ∃ k : ℤ, c = k
theorem aux_mem_lem_2267 {m : ℤ} {c : ℝ} (l : m ≤ c) (h : ⁅w, x⁆ = c • x) : x ∈ submoduleISupDef_2 w m := mem_iSup_of_mem c (mem_iSup_of_mem l (aux_lem_16614.2 h))
theorem le_of_submodule_lem_39 (i : AuxNs1221 w) {m : ℤ} {P : Submodule ℝ G} (h : ∀ k : ℤ, m ≤ k → ∀ x, x ≠ 0 → ⁅w, x⁆ = (k : ℝ) • x → x ∈ P) :
    submoduleISupDef_2 w m ≤ P := iSup₂_le fun c l x e => by
  by_cases n : x = 0
  · exact n ▸ zero_mem _
  obtain ⟨k, rfl⟩ := i c x n (aux_lem_16614.1 e)
  exact h k (Int.cast_le.1 l) x n (aux_lem_16614.1 e)
theorem aux_lem_1433 (i : AuxNs1221 w) : AuxNs4126 (submoduleISupDef_2 w) w := fun b _ m => mem_comap.1 <|
  le_of_submodule_lem_39 i (P := (submoduleISupDef_2 w (b + 1)).comap (ad w - (b : ℝ) • LinearMap.id)) (fun k l x _ e => by
    show ⁅w, x⁆ - (b : ℝ) • x ∈ submoduleISupDef_2 w (b + 1)
    rw [e, ← sub_smul]
    rcases l.eq_or_lt with rfl | l
    · simp
    · exact smul_mem _ _ (aux_mem_lem_2267 (Int.cast_le.2 l) e)) m
theorem i_sup_eq_lem_63 (i : AuxNs1221 ((2 : ℝ) • w)) (μ : ℝ) : ⨆ ν ≥ μ, ev w ν = submoduleISupDef_2 ((2 : ℝ) • w) ⌈2 * μ⌉ := by
  refine le_antisymm (iSup₂_le fun c l x e => ?_) (le_of_submodule_lem_39 i fun k l x _ e => mem_iSup_of_mem (k / 2 : ℝ) (mem_iSup_of_mem
    (by linarith [Int.ceil_le.1 l]) (aux_lem_16614.2 ?_)))
  · by_cases n : x = 0
    · exact n ▸ zero_mem _
    have k : ⁅(2 : ℝ) • w, x⁆ = (2 * c) • x := by rw [smul_lie, aux_lem_16614.1 e, smul_smul]
    obtain ⟨j, r⟩ := i _ x n k
    exact aux_mem_lem_2267 (r ▸ Int.cast_le.2 (Int.ceil_le.2 (by linarith))) k
  · rw [smul_lie] at e
    linear_combination (norm := module) (2 : ℝ)⁻¹ • e

theorem aux_ne_zero_lem_58 (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w) [FiniteDimensional ℝ G] {s : ℝ} (s0 : 0 < s) (m : x ∈ ev w 2)
    (d : 4 * (aux_sym_6353 κ θ (x - (-2 * s) • E) (x - (-2 * s) • E) * aux_sym_6353 κ θ y y) < s ^ 2) : x ∈ AuxNs195 κ θ y w 0 ∧ (E ≠ 0 → x ≠ 0) := by
  have a := aux_mem_lem_2333 (N := 0) (a := 0) ⟨zero_mem _, fun u _ => by simp [aux_sym_2217]⟩ (T.aux_sym_303 P) s0.le
  rw [zero_add, zero_add, smul_smul, mul_comm s (-2)] at a
  have b := aux_mem_lem_2331 P (by linarith) a m (by linarith)
  refine ⟨aux_mem_lem_248 P.toAuxStruct67 (by linarith) b, fun n z => ?_⟩
  have := b.2 E (aux_lem_16614.2 T.top)
  simp only [z, aux_sym_2217, zero_lie, smul_zero, map_zero, LinearMap.zero_apply] at this
  nlinarith [mul_pos s0 (P.aux_lt_lem_13 n)]

theorem AuxNs2322.aux_sym_8398 (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w) : aux_sym_6353 κ θ E E ≤ aux_sym_6353 κ θ y y := by
  have a := P.aux_sym_8686 (T.aux_sym_191 P) T.top (P.aux_eq_lem_9289 (T.aux_sym_191 P) T.top) (by norm_num)
  have b := P.aux_sym_8686 (T.aux_sym_191 P) T.top (T.mid.trans (zero_smul ℝ _).symm) two_ne_zero
  have c := P.aux_sym_4426 (y - E)
  simp only [map_sub, map_add, LinearMap.sub_apply, P.aux_eq_lem_11920 y E] at b c
  linarith

theorem aux_sym_7649 (P : AuxNs5672 κ θ y p) {ι : Type} [Fintype ι] {τ : ι → ℝ} {k : ι → G} (aux_sym_5270 : ∀ j, θ (k j) = -k j)
    (aux_sym_5336 : ∀ j, ⁅k j, ⁅k j, ⁅k j, y⁆⁆⁆ = ⁅k j, y⁆) (aux_sym_5555 : ∀ i j, i ≠ j → ⁅k i, k j⁆ = 0 ∧ ⁅k i, ⁅k j, y⁆⁆ = 0) : ∃ e : ι → G,
      (∀ j, ⁅∑ i, τ i • k i, e j⁆ = τ j • e j ∧ e j - θ (e j) = ⁅k j, y⁆) ∧
        ⁅∑ i, τ i • k i, y - (∑ j, e j + θ (∑ j, e j))⁆ = 0 := by
  have a : ∀ j (v : G), (∀ i, i ≠ j → ⁅k i, v⁆ = 0) → ⁅∑ i, τ i • k i, v⁆ = τ j • ⁅k j, v⁆ := fun j v h => by
    rw [sum_lie, Finset.sum_eq_single j (fun i _ n => by rw [smul_lie, h i n, smul_zero]) (by simp), smul_lie]
  have b := fun j => a j ⁅k j, ⁅k j, y⁆⁆ fun i n => by rw [leibniz_lie, (aux_sym_5555 i j n).1, (aux_sym_5555 i j n).2, zero_lie, lie_zero, add_zero]
  have t : ∀ j, θ ((2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆)) = (2 : ℝ)⁻¹ • (-⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆) := fun j => by
    simp only [map_smul, map_add, P.lie, aux_sym_5270, P.fix, neg_lie, lie_neg, neg_neg]
  refine ⟨fun j => (2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆), fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [lie_smul, lie_add, a j _ fun i n => (aux_sym_5555 i j n).2, b, aux_sym_5336]
    module
  · rw [t]
    module
  · have u : ∀ j, (2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆) + θ ((2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆)) = ⁅k j, ⁅k j, y⁆⁆ :=
      fun j => by rw [t]; module
    rw [map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => u j, lie_sub, lie_sum,
      Finset.sum_congr rfl fun j _ => b j, sum_lie]
    simp only [aux_sym_5336, smul_lie, sub_self]

variable [FiniteDimensional ℝ G]
theorem aux_sym_2504.aux_sym_5892 {r : ℕ} {e f : Fin r → G} (F : aux_sym_2504 e f) (s : Finset (Fin r)) : AuxNs1221 (aux_sym_2504.aux_sym_179 e f s) := fun c x n h => by_contra fun q =>
  n (F.aux_sym_294 (S := ev (aux_sym_2504.aux_sym_179 e f s) c) (P := ⊥) (fun i => aux_lem_5741 (F.eq_zero_of_finset_lem_26 s i) c) (fun m x a b d => by
    choose k hk using (F.wt m x b d).2
    exact absurd ⟨∑ i ∈ s, k i, (aux_eq_lem_3946 b (aux_lem_16614.1 a) (aux_sym_2504.aux_sym_5802 d s)).trans (by simp [hk])⟩ q) (aux_lem_16614.2 h))

theorem aux_sym_6424.aux_sym_209 (F : aux_sym_6424 W) {f : End ℝ G} (h : ∀ b, ∀ x ∈ W b, f x ∈ W (b + 1)) : f ^ finrank ℝ G = 0 := by
  obtain ⟨B, h1, h2⟩ := F.aux_sym_1207
  have : ∀ (k : ℕ) x, (f ^ k) x ∈ W (-B + k) := fun k x => by
    induction k with
    | zero => exact F.anti (by omega) (h2.ge trivial)
    | succ k ih => exact pow_succ' f k ▸ F.anti (by omega) (h _ _ ih)
  exact LinearMap.ext fun x => End.ker_pow_le_ker_pow_finrank f (2 * B).toNat (h1.le (F.anti (by omega) (this _ x)))

theorem aux_sym_6424.aux_sym_4418 (F : aux_sym_6424 W) (s : AuxNs4126 W w) {Δ : ℝ} (d : Δ ≠ 0) (m : z ∈ W 0) {N : ℕ} (n : ad z ^ N = 0) (b : ℤ) :
    W (b + 1) = (W b).map ((ad (Δ • w + z) - (b * Δ) • LinearMap.id) ^ N) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → End ℝ G, ∀ b : ℤ, ad (Δ • w + z) - (b * Δ) • LinearMap.id = f b := ⟨_, fun _ => rfl⟩
  have e : ∀ b x, f b x = Δ • (⁅w, x⁆ - (b : ℝ) • x) + ⁅z, x⁆ := fun b x => by
    rw [← hf]
    show ⁅Δ • w + z, x⁆ - (b * Δ) • x = _
    rw [add_lie, smul_lie]
    module
  have st : ∀ b c, ∀ x ∈ W c, f b x ∈ W c := fun b c x k =>
    e b x ▸ add_mem (smul_mem _ _ (sub_mem (F.aux_sym_5353 (F.aux_sym_6643 s (lie_self w)) c x k) (smul_mem _ _ k))) (F.aux_sym_5353 m c x k)
  have up : ∀ b, ∀ x ∈ W b, (f b ^ N) x ∈ W (b + 1) := fun b x k => by
    have : ∀ j : ℕ, (f b ^ j) x - (ad z ^ j) x ∈ W (b + 1) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        convert add_mem (st b _ _ ih) (smul_mem _ Δ (s b _ (End.pow_apply_mem_of_forall_mem (f' := ad z) j (F.aux_sym_5353 m b) x k))) using 1
        rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, map_sub, e b ((ad z ^ j) x), LieAlgebra.ad_apply]
        abel
    simpa [n] using this N
  have aux_sym_6786 := (LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((f b).restrict (st b (b + 1)))).2
    fun v aux_sym_6589 => Subtype.ext (by_contra fun v0 => by
      obtain ⟨c, c1, c2⟩ := F.top v0
      have aux_sym_10146 := c2 _ v.2
      have aux_sym_5270 : f b v = 0 := congrArg Subtype.val aux_sym_6589
      have aux_sym_5336 : f c v = ((b - c) * Δ) • v.1 := by
        rw [e] at aux_sym_5270 ⊢
        linear_combination (norm := module) aux_sym_5270
      have aux_sym_5555 := up c v c1
      rw [End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 aux_sym_5336, v0⟩, smul_mem_iff _ (pow_ne_zero _ (mul_ne_zero
        (sub_ne_zero.2 (Int.cast_injective.ne (by omega))) d))] at aux_sym_5555
      have := c2 _ aux_sym_5555
      omega)))
  rw [hf]
  refine le_antisymm (fun x k => ?_) (map_le_iff_le_comap.2 (up b))
  have : ∀ j : ℕ, ∃ v ∈ W (b + 1), (f b ^ j) v = x := fun j => by
    induction j with
    | zero => exact ⟨x, k, rfl⟩
    | succ j ih =>
      obtain ⟨v, a, rfl⟩ := ih
      obtain ⟨u, r⟩ := aux_sym_6786 ⟨v, a⟩
      exact ⟨u, u.2, by rw [pow_succ, End.mul_apply, show f b u = v from congrArg Subtype.val r]⟩
  exact (this N).imp fun v a => ⟨F.anti (by omega) a.1, a.2⟩

variable (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w) (i : AuxNs1221 w)
include P T i
theorem aux_le_lem_985 : (∀ m, 3 ≤ m → submoduleISupDef_2 w m = ⊥) ∧ (∀ m, m ≤ -2 → submoduleISupDef_2 w m = ⊤) ∧ submoduleISupDef_2 w 2 = ev w 2 := by
  have b : ∀ (c : ℝ) (x : G), x ≠ 0 → ⁅w, x⁆ = c • x → -2 ≤ c ∧ c ≤ 2 := fun c x n e =>
    abs_le.1 (le_of_not_gt fun k => n (T.aux_sym_7269 c x k e))
  have b' : ∀ (k : ℤ) (x : G), x ≠ 0 → ⁅w, x⁆ = (k : ℝ) • x → k ≤ 2 := fun k x n e => by exact_mod_cast (b k x n e).2
  refine ⟨fun m l => le_bot_iff.1 (le_of_submodule_lem_39 i fun k r x n e => absurd (b' k x n e) (by omega)), fun m l => top_le_iff.1
    (aux_lem_7927 (P.aux_sym_5505 (T.aux_sym_191 P)) (fun _ _ => trivial) fun c x _ n e => aux_mem_lem_2267 (le_trans (by exact_mod_cast l) (b c x n e).1) e),
    le_antisymm (le_of_submodule_lem_39 i fun k r x n e => ?_) fun x e => aux_mem_lem_2267 (by norm_num) (aux_lem_16614.1 e)⟩
  obtain rfl := le_antisymm r (b' k x n e)
  exact aux_lem_16614.2 (by exact_mod_cast e)

theorem aux_lem_33207 : aux_sym_6424 (submoduleISupDef_2 w) ∧ Dual κ (submoduleISupDef_2 w) := by
  obtain ⟨a, b, -⟩ := aux_le_lem_985 P T i
  refine ⟨⟨fun _ _ l => le_of_submodule_lem_39 i fun k r x _ e => aux_mem_lem_2267 (Int.cast_le.2 (l.trans r)) e, ⟨3, a 3 le_rfl, b _ (by norm_num)⟩,
    fun b c x m z r => ?_⟩, fun b x => ⟨fun m u r => le_of_submodule_lem_39 i (P := LinearMap.ker (κ u)) (fun k l x _ e =>
      le_of_submodule_lem_39 i (P := LinearMap.ker (κ.flip x)) (fun j l' u _ e' => P.aux_sym_3011 e' e (by exact_mod_cast (by omega : j + k ≠ 0))) r) m,
        fun h => ?_⟩⟩
  · refine le_of_submodule_lem_39 i (P := (submoduleISupDef_2 w (b + c)).comap (ad x)) (fun k l z _ e => ?_) r
    show ⁅x, z⁆ ∈ submoduleISupDef_2 w (b + c)
    rw [← lie_skew, neg_mem_iff]
    exact le_of_submodule_lem_39 i (P := (submoduleISupDef_2 w (b + c)).comap (ad z)) (fun j l' x _ e' => aux_mem_lem_2267 (by exact_mod_cast (by omega : b + c ≤ k + j))
      (aux_eq_lem_4061 e e')) m
  · have m : ∀ x, x ∈ ⨅ u ∈ submoduleISupDef_2 w (b + 1), LinearMap.ker (κ u) ↔ ∀ u ∈ submoduleISupDef_2 w (b + 1), κ u x = 0 := by simp
    refine aux_lem_7927 (P.aux_sym_5505 (T.aux_sym_191 P)) (fun x r => (m _).2 fun u q => ?_) (fun c x r n e => ?_) ((m x).2 h)
    · exact neg_eq_zero.1 ((P.aux_decl_130 w u x).symm.trans ((m _).1 r _ (i_sup_of_submodule_lem (fun c => fun v q => by
        by_cases l : ((b + 1 : ℤ) : ℝ) ≤ c
        · rw [iSup_pos l] at q ⊢
          exact aux_lem_5741 (lie_self w) c v q
        · rw [iSup_neg l] at q ⊢
          rw [show v = 0 from q, lie_zero]
          rfl) u q)))
    · obtain ⟨k, rfl⟩ := i c x n e
      refine aux_mem_lem_2267 (Int.cast_le.2 (le_of_not_gt fun l => n (P.aux_eq_zero_lem_1274 ?_))) e
      rw [AuxStruct67.aux_sym_1750, ← P.iso, (m _).1 r _ (aux_mem_lem_2267 (by exact_mod_cast (by omega : b + 1 ≤ -k)) (P.aux_eq_lem_9289 (T.aux_sym_191 P) e)), neg_zero]

theorem aux_iff_lem_1232 : z ∈ submoduleISupDef_2 w 0 ↔ AuxNs3073 z (ev w 2) := by
  obtain ⟨F, D⟩ := aux_lem_33207 P T i
  refine ⟨fun m => (aux_le_lem_985 P T i).2.2 ▸ F.aux_sym_5353 m 2, fun s => (D 0 z).2 fun u m =>
    le_of_submodule_lem_39 i (P := LinearMap.ker (κ.flip z)) (fun k l x _ e => ?_) m⟩
  have aux_sym_5336 : (1 : ℝ) ≤ k := by exact_mod_cast l
  have a := T.aux_sym_7269 _ _ (lt_abs.2 (.inl (by linarith))) (aux_eq_lem_4061 T.top e)
  have b := P.aux_sym_3011 (aux_eq_lem_4061 (P.aux_eq_lem_9289 (T.aux_sym_191 P) T.top) e) (aux_lem_16614.1 (s E (aux_lem_16614.2 T.top))) (by linarith)
  have c := congrArg (κ · z) e
  rw [← lie_skew z, map_neg, ← P.aux_decl_130] at b
  simp only [T.eq, smul_lie, lie_lie, a, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, b, smul_zero] at c
  exact (mul_eq_zero.1 c.symm).resolve_left (by linarith)

theorem aux_lem_20697 {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : aux_sym_9152 ρ φ₁) (aux_sym_1726 : ∀ φ ψ u x, κ (ρ ψ u) x = 0 → κ (ρ ψ u) (ρ φ x) = 0)
    (aux_sym_1009 : aux_sym_3464 ρ (ev w 2)) (m : ℤ) : aux_sym_3464 ρ (submoduleISupDef_2 w m) := by
  obtain ⟨a, b, c⟩ := aux_le_lem_985 P T i
  have D := (aux_lem_33207 P T i).2
  have q : ∀ b, aux_sym_3464 ρ (submoduleISupDef_2 w (b + 1)) → aux_sym_3464 ρ (submoduleISupDef_2 w (-b)) := fun b h φ x k => (D b _).2 fun u r =>
    R.r1 (LinearMap.ker (κ.flip (ρ φ x))) u fun ψ => aux_sym_1726 φ ψ u x ((D b x).1 k _ (h ψ u r))
  have aux_sym_6612 : aux_sym_3464 ρ (submoduleISupDef_2 w 0) := fun φ z k => (aux_iff_lem_1232 P T i).2 fun x r => R.r1 ((ev w 2).comap (ad (ρ φ z))) x fun ψ => by
    show ⁅ρ φ z, ρ ψ x⁆ ∈ ev w 2
    rw [← lie_skew, neg_mem_iff, ← R.r2, ← lie_skew]
    exact aux_sym_1009 φ _ (neg_mem ((aux_iff_lem_1232 P T i).1 k _ (aux_sym_1009 ψ x r)))
  rw [← c] at aux_sym_1009
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ m = 2 ∨ m = 1 ∨ m = 0 ∨ m = -1) with l | l | rfl | rfl | rfl | rfl
  · rw [a m l]
    exact fun φ x k => (congrArg (ρ φ) (show x = 0 from k)).trans (map_zero _)
  · rw [b m l]
    exact fun _ _ _ => trivial
  · exact aux_sym_1009
  · simpa only [neg_neg] using q (-1) (by rwa [neg_add_cancel])
  · exact aux_sym_6612
  · exact q 1 (by rwa [one_add_one_eq_two])

theorem trace_linear_map_eq_lem_3 {π : ℤ → End ℝ G} (h : ∀ m v, π m v ∈ submoduleISupDef_2 w m ∧ (v ∈ submoduleISupDef_2 w m → π m v = v)) (m : z ∈ submoduleISupDef_2 w 0) :
    κ z w = LinearMap.trace ℝ G (ad z * (π 2 + π 1 + π 0 + π (-1) - 1 - 1)) := by
  obtain ⟨a, b, -⟩ := aux_le_lem_985 P T i
  have F := (aux_lem_33207 P T i).1
  rw [P.tr, ← sub_eq_zero, ← map_sub, ← mul_sub]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨_, F.aux_sym_209 fun c x k => F.aux_sym_5353 m _ _ ?_⟩).eq_zero
  show ⁅w, x⁆ - (π 2 x + π 1 x + π 0 x + π (-1) x - x - x) ∈ submoduleISupDef_2 w (c + 1)
  have q : ∀ j, π j x - (if j ≤ c then x else 0) ∈ submoduleISupDef_2 w (c + 1) := fun j => by
    split_ifs with l
    · rw [(h j x).2 (F.anti l k), sub_self]
      exact zero_mem _
    · rw [sub_zero]
      exact F.anti (by omega) (h j x).1
  have s := sub_mem (aux_lem_1433 i c x k) (add_mem (add_mem (add_mem (q 2) (q 1)) (q 0)) (q (-1)))
  rcases (by omega : 3 ≤ c ∨ c ≤ -3 ∨ c = 2 ∨ c = 1 ∨ c = 0 ∨ c = -1 ∨ c = -2) with l | l | l
  · simp [show x = 0 from (a c l).le k]
  · exact (b _ (by omega)).ge trivial
  convert s using 1
  rcases l with rfl | rfl | rfl | rfl | rfl <;> norm_num only [if_true, if_false] <;> module

end aux_sym_6671.N.A
