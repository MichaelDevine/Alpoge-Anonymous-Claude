import Proofs.Matrix.MatrixDetIdealEq8
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPolynomial
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : aux_sym_8950 p W m}
theorem aux_lem_28916 (h : AuxNs4262 p O) (q : (aux_sym_6695 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (aux_lem_465 h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (aux_lem_4324 h q k).dvd⟩
variable (w : aux_sym_4396 p W)
include w
theorem ring_hom_eq_of_ideal_finset_lem (aux_sym_4847 : mvpolyDetRingHomDef) (un : auxDef_7272) {φ} (o : aux_sym_8272 p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → aux_sym_8950 p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, aux_sym_10576 U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (aux_sym_6695 p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), aux_sym_8272 p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, aux_sym_1323, aux_sym_1492⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((aux_sym_4847 p W m U w).1 _ _ c) ψ (j.comp z) Q a.self aux_sym_1323 (aux_sym_1492.trans
      (le_antisymm (fun _ u => aux_sym_6671.aux_sym_6522.aux_le_lem j u) fun r u => mem_span_singleton.2 (o.aux_decl_279 a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem aux_sym_2967 (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) {t : Fin m → R}
    (aux_sym_4369 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ aux_sym_6695 p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, AuxNs462 (aux_sym_6695 p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : AuxNs4262 p O) (q : (aux_sym_6695 p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.aux_sym_4509, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := aux_sym_4369
  obtain ⟨n, a, b, e1, e2⟩ := aux_sym_2 _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := aux_sym_6695 p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := aux_sym_6695 p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (aux_sym_7848 (z.comp x)) (aux_sym_7848 ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((aux_lem_11361 pa.2 isUnit_one (by simpa using of_ring_hom_lem_150 (y.comp x) (aux_lem_29374.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : aux_sym_9729 e (3 * M)}
  {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem of_ring_hom_coprime_lem {E₀} (r : aux_sym_9152 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : AuxNs5395 e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ aux_sym_444 Γ', ringHomDef_130 N a' κ ξ aux_sym_444 Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ aux_sym_444 Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, aux_sym_444, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := aux_decl_638 r c m m' o t
    have := aux_lem_25522 e.ι (k ξ aux_sym_444 _ ⟨α, y, o, t⟩)
    rwa [aux_eq_lem_13763, RingHom.comp_id] at this
theorem aux_lem_12674 {ξ aux_sym_444 Γ} (h : ringHomDef_130 N a' κ ξ aux_sym_444 Γ) : AuxNs5395 e N a a' κ (.id _) ξ aux_sym_444 Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  aux_lem_18726 _ (by rw [aux_eq_lem_13763, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem eq_of_ring_hom_lem_131 (w : auxDef_6781) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : AuxNs462 (aux_sym_6695 p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (aux_sym_10933.aux_exists_lem_184 e m).elim fun _ l => ((aux_sym_10933.aux_lem_7800 e m l).aux_sym_4369 _ _ (aux_sym_8840 w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => aux_sym_10933.aux_lem_8257 x (a.t i)).unique ⟨h, k⟩ ⟨aux_sym_10933.aux_lem_8257 x, fun _ => rfl⟩
def ringHomDef_4 : Prop := primeDef_117 fun {_ _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, AuxNs4262 p O →
  (aux_sym_6695 p O).IsMaximal → AuxNs5395 e N a a' κ j x x' Γ → aux_sym_7730 e a' j x'
theorem aux_lem_13352 (w : auxDef_6781) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : auxDef_12116) (nb : aux_sym_4453) (aux_sym_638 : aux_sym_8605) : ringHomDef_4 := aux_lem_24481 nb <| aux_lem_24481 aux_sym_638 <|
    aux_decl_580 fun D _ p _ e _ h3 _ ⟨E₀, aux_sym_638⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have aux_sym_8840 := aux_sym_8840 w e.toLoc
  obtain ⟨B, _, i, y, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_10091 p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ aux_decl_168 ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_sym_3403 a'.aux_sym_4369)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => aux_sym_8840.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : aux_sym_1547 e := ⟨B, i.comp C, fun l => i (X l), aux_sym_8407, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨aux_sym_7014, rfl⟩, -⟩ := aux_sym_9087 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun aux_sym_7014 _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := ring_hom_eq_lem_53 aux_sym_8840 aux_sym_4847 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using aux_sym_2967 aux_sym_8840 aux_sym_2 cl a'.aux_sym_4369 (eq_of_ring_hom_lem_131 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun aux_sym_5404 (X l)) z pa q Empty.elim
    (fun aux_sym_444 _ => ∃ ξ Γ', ringHomDef_130 (a := a) N a' κ ξ aux_sym_444 Γ') 1 (fun f k => by
      have := of_ring_hom_coprime_lem aux_sym_638 c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ aux_sym_444 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k aux_sym_444 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v aux_sym_8840.2.1.2 (aux_lem_4324 aux_sym_8840.2.1 aux_sym_8840.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.aux_sym_4775 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.aux_sym_4775 z') g).symm
def AuxNs238 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ aux_sym_8795 D p 3, ∀ κ₂ ∈ aux_sym_8795 D p 3,
  ∀ (U : aux_sym_1547 e) x x₂ Γ, aux_sym_4940 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.aux_sym_4509, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → ringHomDef_130 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    AuxNs5395 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem aux_decl_399 (aux_sym_4243 : ringHomDef_107) (on : aux_sym_605) : AuxNs238 := aux_lem_24481 aux_sym_4243 <| aux_lem_24481 on <|
    aux_decl_580 fun D C p _ e _ h3 _ on _ aux_sym_4243 M aux_sym_3979 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (aux_sym_4243 M aux_sym_3979 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (aux_eq_lem_11743 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, aux_sym_9003, -, -, -, aux_sym_2799⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := aux_mem_lem_1823 (fun _ => aux_lem_12701 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [aux_sym_9219 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (aux_lem_14134 l k₁ t))
    ⟨aux_lem_14134 l k₂ t₂, M, aux_sym_3979, a, m, a₂, m₂, U, x, x₂, _, F₂.aux_decl_314 (aux_lem_4726 s2), z, s, aux_lem_23012 (aux_lem_4726 s2) t₂⟩
    M aux_sym_3979 a₁ m₁ M aux_sym_3979 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [aux_lem_12298, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799] at v₂
  refine aux_lem_12674 ⟨aux_sym_5088 γ, _, aux_lem_14176 cd hb' k, aux_lem_11085 k, ?_, E₁, E₂, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ v₁, v₂, ?_⟩
  · have := aux_lem_707 (aux_iff_lem_890.1 k₁.2.2) (aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_24390 γ) (aux_lem_4726 t2)) (aux_eq_lem_7517 (p := p) (aux_sym_5088 γ) α ▸ s2))
    rwa [mul_assoc, aux_eq_lem_4967 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : AuxStruct153 e => x * aux_decl_38 α⁻¹) w₂
    simp only [aux_eq_lem_12289, Matrix.mul_assoc, aux_eq_lem_4216 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end aux_sym_6671.aux_sym_6390.aux_sym_6650
