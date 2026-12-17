import Proofs.NumberField.NumberFieldIdealLocalRingNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrix195
import Proofs.Derivation.DerivationMvpolyPoly69

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs2828
open Matrix NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_9640
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y : aux_sym_3583 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : aux_sym_7836.AuxNs4060 s.N l} {ι B : Type} [CommRing B]

theorem aux_lem_14427 {n : ℕ} {a b c : aux_sym_5046 n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem aux_mem_lem_931 (r : ℚ) : (r : W.F) ∈ aux_sym_2745 W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem aux_le_lem_246 (h : ∀ r : ℚ, (r : W.F) ∈ T) : aux_sym_2745 W.F ⊤ ≤ W.aux_sym_5530 T := aux_le_lem_7038 fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem mem_of_ring_hom_subfield_lem_2 (o : W.AuxNs231 O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := aux_sym_6390.aux_sym_1455.ext (inclusion (aux_le_lem_7668 (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.aux_sym_5530 T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := aux_ne_zero_lem_1071 o
  have z : W.Z ⊤ i ≤ W.aux_sym_5530 T := aux_sym_3820 (aux_le_lem_246 q) fun l => aux_le_lem_7668 (f l)
  have t : ∀ b : W.aux_sym_5530 T, b.1 ∈ W.aux_sym_5530 (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (aux_lem_5364 z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := aux_sym_3820 (S := (k.toSubring.comap χ).map (W.aux_sym_5530 T).subtype) (fun x w => ⟨⟨x, aux_le_lem_246 q w⟩, c _ (aux_lem_5364
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ aux_le_lem_7668 (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => aux_le_lem_7668 (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (aux_le_lem_246 (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion aux_le_lem_7668 ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, aux_le_lem_3048 z hm⟩ ^ n * inclusion aux_le_lem_7668 a) u
  have v : χ ⟨h, aux_le_lem_3048 z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, aux_le_lem_3048 (sup_le aux_le_lem_7668 (aux_le_lem_246 q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def aux_sym_4569 (r : W.S j ≤ S) (e : Fin s.m → aux_sym_10287 S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : aux_sym_10287 R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem aux_sym_4569.eq {r : W.S j ≤ S} {e} (h : aux_sym_4569 r e) {φ : S →+* B} {δ : aux_sym_10287 B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → aux_sym_5046 D.n ℚ) (ω : aux_sym_4014)
structure aux_sym_7419 (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : aux_sym_5046 s.N B) (c' w : B) (δ : Fin s.m → aux_sym_10287 B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  aux_sym_9701 : ∀ i, c.map (pr i) = W.c j j' (α i)
  aux_sym_4542 : ∀ i, pr i w = algebraMap _ _ ω
  aux_sym_5355 : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def aux_sym_9917 (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : aux_sym_5046 s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : aux_sym_5046 s.N B} {c' w : B} {δ : Fin s.m → aux_sym_10287 B}
  (A : W.AuxNs5052 H N)
section
variable (z : aux_sym_7419 j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem aux_sym_7419.aux_sym_60 : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem aux_sym_7419.le (g : aux_sym_9917 μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : aux_sym_2745 W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.aux_sym_9701, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.aux_sym_9701 i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.aux_sym_4542 i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem aux_sym_7419.aux_decl_92 (k : ∀ i, aux_sym_10430 D D d (α i)) : (W.P j).aux_sym_328 (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  of_ring_hom_lem_224 z.inj z.aux_sym_5355 ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.aux_sym_9701]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem aux_sym_7419.aux_decl_385 (reg : auxDef_9754) (g : aux_sym_9917 μ μ' ρ c c' w) (k : aux_sym_10430 D D d (α i)) (o : W.AuxNs231 O L (W.i j) S) (o' : W.AuxNs231 O L (W.i j') S') :
    (pr i).range ≤ W.aux_sym_5530 (S ⊔ W.pS (α i) S' ⊔ aux_sym_2745 W.F ⊤) ∧ W.AuxNs231 ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (aux_le_lem_1040 (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (aux_le_lem_8333 (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (aux_sym_2745 W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (aux_le_lem_1040 (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans aux_le_lem_7668))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.aux_mem_lem_1327 k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans aux_le_lem_7668))
    (le_inf aux_le_lem_8342 (le_sup_right.trans aux_le_lem_7668)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact det_lem_55 fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, aux_lem_31094 A k o o' (A.aux_sym_1398 j) (A.aux_sym_1398 j') (fun l => r' (A.aux_mem_lem_1739 l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.aux_sym_60 i).1 (z.aux_sym_60 i).2.1 t.1 t.2⟩
theorem aux_sym_7419.ev (g : aux_sym_9917 μ μ' ρ c c' w) (k : aux_sym_10430 D D d (α i)) {ε ε'} (h : W.aux_sym_3628 y ε) (h' : W.aux_sym_3628 (aux_sym_79 (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (aux_sym_79 (α i) y) * aux_decl_38 (α i) = c.map x * W.E j y := by
  have m := h.aux_sym_208
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.aux_sym_81 r')
  obtain ⟨X, t⟩ := aux_eq_lem_11627 (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * aux_decl_38 (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (aux_decl_38 _), ← aux_eq_lem_12289,
        aux_eq_lem_8832 k, aux_eq_lem_8533, Matrix.mul_one]
    simpa [n] using congrArg det this
  let aux_sym_9065 : aux_sym_5046 s.N (W.L y) := of fun a b => ⟨_, (e a b).aux_sym_208⟩
  have v := (A.loc y m).2 aux_sym_9065.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix aux_sym_9065 = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show aux_sym_9065.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det aux_sym_9065] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.aux_sym_3628 y x := Exists.intro _ <| aux_sym_9066 m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).aux_sym_208) (aux_le_lem_7038 fun c _ => (A.aux_lem_23390 m c).aux_sym_208)
    (fun a b => (e a b).aux_sym_208) v)
  have P : ∀ b a, pr i b = a → W.aux_sym_9184 y a _ := fun b a e => (congrArg (W.aux_sym_9184 y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).aux_lem_361 (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).aux_lem_361 ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.aux_sym_4542 i)).aux_lem_361 (A.aux_lem_23390 m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).aux_lem_361 (P _ _ (congrFun₂ (z.aux_sym_9701 i) a b))))⟩
end
include A
theorem aux_sym_3308 (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, aux_sym_4569 r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := aux_sym_1508 _ _ _ ((((aux_sym_3403 _ _ _ (A.aux_sym_4369 j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : aux_sym_4569 r e := fun R _ φ δ => (k e h).2 R φ _ (of_ring_hom_lem_147 φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.aux_sym_4369 j).2.2.2.1 l _).symm.trans (by
    rw [((A.aux_sym_4369 j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem aux_sym_490 (k : ∀ i, aux_sym_10430 D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : aux_sym_4569 r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      aux_sym_7419 j j' α ω pr μ μ' ρ c c' w δ ∧ aux_sym_9917 μ μ' ρ c c' w := by
  choose δ hδ using fun l => aux_eq_lem_14766 (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : aux_sym_5046 s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : aux_sym_7419 j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := t
  have st : ∀ l, aux_sym_331 (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := mem_of_subring_lem_24 (A.aux_sym_4369 j).2.1 (A.aux_sym_4369 j).2.2.1.1 (z.aux_decl_92 A r r' k) (fun _ => t1 _) (fun _ => t2 _) aux_sym_8421 l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨aux_sym_9222 a, x _ fun i => ?_⟩,
      fun a b => ⟨aux_sym_8421 a b, v a b⟩, mem_of_subring_lem_9 (det_lem_55 fun a b => ⟨aux_sym_8421 a b, v a b⟩) aux_sym_9739 z.un, aux_sym_7625, x _ fun _ => aux_eq_zero_lem_1720 _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => aux_decl_502 (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ aux_sym_9222,
    of fun a b => ⟨_, aux_sym_8421 a b⟩, ⟨_, aux_sym_9739⟩, ⟨_, aux_sym_7625⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, aux_sym_6438 a b, rfl⟩, ⟨_, aux_sym_6135, rfl⟩, _, aux_sym_1912, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : aux_sym_360 p} (P : W.AuxNs635 N v)
include P
theorem aux_sym_7419.aux_decl_16 (z : aux_sym_7419 j j' α ω pr μ μ' ρ c c' w δ) (pt : AuxNs189) (aux_sym_8472 : auxDef_5913) (aux_sym_868 : complexDef_492) (r : W.aux_decl_14 v.V L j S) (r' : W.aux_decl_14 v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ AuxNs2220 v D L e o α₀) (op : W.AuxNs231 ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : aux_sym_4014), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : aux_sym_4014), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ AuxNs2220 v D L e o α₀, ∃ y, W.aux_sym_3628 y (x.comp μ) ∧
      W.aux_sym_3628 (aux_sym_79 β y) (x.comp μ') ∧ W.E j' (aux_sym_79 β y) * aux_decl_38 β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.aux_sym_60 i).1) op
  have m := t.aux_sym_208
  have m' := aux_mem_lem_1993 k.1 m
  have t : ∀ b a, pr i b = a → W.aux_sym_9184 y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.aux_sym_9184 y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.aux_sym_9184 (aux_sym_79 (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.auxDef_241 S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).aux_lem_361 (A.aux_lem_23390 m b))).symm.trans (h _ b rfl)
  have f' : W.auxDef_241 S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).aux_lem_361 (A.aux_lem_23390 m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.aux_sym_6944 σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := aux_exists_lem_121 k₀ r.aux_sym_10587.1.1 r.aux_sym_10587.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := aux_exists_lem_121 k₀ r.aux_sym_10587.1.1 r.aux_sym_10587.1.2 m'
  replace c₁ := aux_lem_30736 c₁ c₀
  replace c₂ := aux_lem_30736 c₂ c₀
  obtain ⟨v1, v2, -⟩ := aux_sym_8472 D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, h_step_21579, aux_sym_3262, rfl⟩ := v1 _ a' k₂
  have g : W.aux_sym_3628 y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.aux_sym_6944 σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.aux_sym_3628 (aux_sym_79 β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.aux_sym_6944 σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := aux_lem_11557 A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ h_step_21579).2 y' g.aux_sym_208 (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨h_step_21579, aux_lem_14427 ((v2 _ _ a' β k₂ aux_sym_3262).2.2.1 p _ L rfl cp r.aux_sym_10587.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ aux_sym_3262 (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').aux_lem_361 ((aux_sym_868 D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ aux_sym_3262).2.1 b b' _ (t _ _ (congrFun₂ (z.aux_sym_9701 i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem aux_lem_27703 (c : aux_sym_1951 p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem lt_of_complex_lem_17 {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def aux_sym_1797 (a : AuxStruct121 v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.aux_sym_7508 x y E → x o.1 = ζ ^ o.2}
include A P
theorem aux_sym_7565 (aux_sym_7045 : auxDef_13510) (sat : auxDef_6004) {R : Type} [CommRing R] {δ : W.AuxStruct249 v L R} {a : AuxStruct121 v C s L} {ι : R →+* a.R} (h : AuxNs346 a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : aux_sym_1797 a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : aux_sym_4014), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, aux_sym_3558, aux_sym_8152, ⟨f, aux_sym_4369, -⟩, -⟩ := (aux_sym_7045 p _ R _ P.pr.1 δ.aux_sym_8744).2 a.R ι h.cp
  have := δ.aux_sym_8744.2.2
  have := (RingEquiv.ofBijective _ aux_sym_8152).symm.toMulEquiv.isDomain _
  have aux_sym_6198 := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, h_step_41578, -⟩ := aux_sym_6198 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have aux_sym_7755 := (aux_sym_5049 v x₀).charZero
  have ev : ∀ {x y E}, a.aux_sym_7508 x y E → ∀ b : δ.S, W.aux_sym_9184 y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, aux_sym_8218, t⟩ := aux_sym_6069 (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 aux_sym_4369).2.2)
  refine ⟨aux_sym_3558, aux_sym_7755, fun b u e w => ?_, q, aux_sym_8218, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine aux_lem_27703 (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (lt_of_complex_lem_17 ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := aux_sym_6198 _ c
    have r := ev o (inclusion δ.aux_sym_8942.le u)
    refine (lt_of_complex_lem_17 g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.aux_lem_10138 r.1 b).aux_lem_361 (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.aux_sym_7508 x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).aux_lem_361 (u ▸ A.aux_lem_23390 (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.aux_sym_7508 x y E} x₀ x (fun _ => aux_lem_465 P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w h_step_41578).symm))).trans (w h_step_41578)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap aux_sym_4014 W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end aux_sym_6671.aux_sym_2206.AuxNs2828
